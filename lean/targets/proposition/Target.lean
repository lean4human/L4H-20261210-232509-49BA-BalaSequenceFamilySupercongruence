import Mathlib

def wishpool_target_prop : Prop :=
  let geom : ℕ → PowerSeries ℚ := fun m =>
    Finset.sum (Finset.range m) (fun i => (PowerSeries.X : PowerSeries ℚ) ^ i)
  let g : ℕ → PowerSeries ℚ := fun k =>
    (geom (k + 1)) ^ (k + 1) * ((geom k) ^ k)⁻¹
  let u : ℕ → ℕ → ℚ := fun k m =>
    PowerSeries.coeff m ((g k) ^ m)
  ∀ (k p n t : ℕ), 2 ≤ k → Nat.Prime p → 5 ≤ p → 0 < n → 0 < t →
    ∃ q : ℤ,
      u k (n * p ^ t) - u k (n * p ^ (t - 1)) = (p : ℚ) ^ (3 * t) * (q : ℚ)
