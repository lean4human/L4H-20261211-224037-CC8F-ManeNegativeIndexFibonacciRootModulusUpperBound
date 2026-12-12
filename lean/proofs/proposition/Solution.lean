-- trureturing-ref: 30bd31a29f11fa0d00ec7d42af633e6e301703b0
import Target
import D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound

open Polynomial
open scoped BigOperators
open D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound (amplitude conjecture_6_6_upper_bound)
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F)

private theorem sequence_eq_on_le_one (k : ℕ) (hk : 3 ≤ k) (g : ℤ → Polynomial ℤ)
    (hone : g 1 = 1)
    (hzero : ∀ m : ℤ, -((k : ℤ) - 2) ≤ m → m ≤ 0 → g m = 0)
    (hrec : ∀ m : ℤ, g m = g (m + (k : ℤ)) -
      ∑ j ∈ Finset.Ico 1 k, (X : Polynomial ℤ) ^ j * g (m + (j : ℤ)))
    (n : ℤ) (hn : n ≤ 1) : g n = F k n := by
  have hagree : ∀ m : ℕ, g (1 - (m : ℤ)) = a k m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m = 0
      · subst m
        rw [a, if_pos (show (0 : ℕ) = 0 from rfl)]
        simpa only [Nat.cast_zero, sub_zero] using hone
      by_cases hsmall : m < k
      · rw [a, if_neg hm, if_pos (Or.inr hsmall)]
        exact hzero _ (by omega) (by omega)
      rw [a, if_neg hm, if_neg (show ¬ (k = 0 ∨ m < k) by omega)]
      rw [hrec (1 - (m : ℤ))]
      have hindex : 1 - (m : ℤ) + (k : ℤ) = 1 - ((m - k : ℕ) : ℤ) := by omega
      rw [hindex, ih (m - k) (by omega)]
      apply congrArg (fun total : Polynomial ℤ => a k (m - k) - total)
      -- The exponent k - (j.val + 1) runs through the target interval in reverse.
      symm
      refine Finset.sum_bij (fun j _ => k - (j.val + 1)) ?_ ?_ ?_ ?_
      · intro j _
        have hj := j.isLt
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ hij
        have hi := i.isLt
        have hj := j.isLt
        change k - (i.val + 1) = k - (j.val + 1) at hij
        apply Fin.ext
        omega
      · intro j hj
        obtain ⟨hj₁, hjk⟩ := Finset.mem_Ico.mp hj
        refine ⟨⟨k - j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        change k - (k - j - 1 + 1) = j
        omega
      · intro j _
        have hj := j.isLt
        change X ^ (k - (j.val + 1)) * a k (m - k + (j.val + 1)) =
          X ^ (k - (j.val + 1)) * g (1 - (m : ℤ) + ((k - (j.val + 1) : ℕ) : ℤ))
        have hshift : 1 - (m : ℤ) + ((k - (j.val + 1) : ℕ) : ℤ) =
            1 - ((m - k + (j.val + 1) : ℕ) : ℤ) := by omega
        rw [hshift, ih (m - k + (j.val + 1)) (by omega)]
  have hindex : 1 - ((1 - n).toNat : ℤ) = n := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 1 - n)]
    omega
  change g n = a k (1 - n).toNat
  simpa only [hindex] using hagree (1 - n).toNat

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk g hone hzero hrec n hn hp z hz hroot
  rw [sequence_eq_on_le_one k hk g hone hzero hrec n (by omega)] at hp hroot
  let p := (F k n).map (Int.castRingHom ℂ)
  have hpmap : p ≠ 0 := by
    intro he
    apply hp
    apply Polynomial.ext
    intro i
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff i) he
    simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero] at hc ⊢
    change (((F k n).coeff i : ℤ) : ℂ) = 0 at hc
    exact_mod_cast hc
  let values : Set ℝ := (fun x : ℂ => ‖x‖ ^ k) ''
    {x : ℂ | x ≠ 0 ∧ p.eval x = 0}
  have hfinite : values.Finite :=
    ((Polynomial.finite_setOfPred_isRoot hpmap).subset (fun _ hx => hx.2)).image _
  have hmem : ‖z‖ ^ k ∈ values := ⟨z, ⟨hz, hroot⟩, rfl⟩
  have hbound := conjecture_6_6_upper_bound hk hn
  rw [amplitude, if_neg hp] at hbound
  change sSup values ≤ _ at hbound
  exact (le_csSup hfinite.bddAbove hmem).trans hbound
