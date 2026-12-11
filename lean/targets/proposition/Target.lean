import Mathlib

def wishpool_target_prop : Prop := (
∀ (k : ℕ), 3 ≤ k →
  ∀ (F : ℤ → Polynomial ℤ),
    F 1 = 1 →
    (∀ m : ℤ, -((k : ℤ) - 2) ≤ m → m ≤ 0 → F m = 0) →
    (∀ m : ℤ,
      F m = F (m + (k : ℤ)) -
        Finset.sum (Finset.Ico 1 k) (fun j : ℕ =>
          (Polynomial.X : Polynomial ℤ) ^ j * F (m + (j : ℤ)))) →
    ∀ n : ℤ, n < 0 → F n ≠ 0 →
      ∀ z : ℂ, z ≠ 0 →
        ((F n).map (Int.castRingHom ℂ)).eval z = 0 →
        ‖z‖ ^ k ≤ ((Int.natAbs n / k : ℕ) : ℝ)
)
