import Mathlib
import Target

private lemma Bala49BA.geom_mul_one_sub_X (m : ℕ) :
    (Finset.sum (Finset.range m) (fun i => (PowerSeries.X : PowerSeries ℚ) ^ i)) *
      (1 - PowerSeries.X) = 1 - PowerSeries.X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma Bala49BA.coeff_one_sub_X_pow (d k : ℕ) (hk : k < d) :
    PowerSeries.coeff k ((1 : PowerSeries ℚ) - PowerSeries.X ^ d) = if k = 0 then 1 else 0 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h2
  · omega
  · ring
  · omega
  · ring

private lemma Bala49BA.coeff_one_sub_X_pow_self (d : ℕ) (hd : 0 < d) :
    PowerSeries.coeff d ((1 : PowerSeries ℚ) - PowerSeries.X ^ d) = -1 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have h0 : d ≠ 0 := hd.ne'
  simp [h0]

private lemma Bala49BA.coeff_pow_zero (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 0 (f ^ n) = (PowerSeries.coeff 0 f) ^ n := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]

private lemma Bala49BA.coeff_mul_eq (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma Bala49BA.coeff_one_sub_X6_pow30 (k : ℕ) (hk : k ≤ 5) :
    PowerSeries.coeff k (((1 : PowerSeries ℚ) - PowerSeries.X ^ 6) ^ 30) =
      if k = 0 then 1 else 0 := by
  have hgen : ∀ n : ℕ, ∀ j ≤ 5,
      PowerSeries.coeff j (((1 : PowerSeries ℚ) - PowerSeries.X ^ 6) ^ n) =
        if j = 0 then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro j _
      simp [PowerSeries.coeff_one]
    | succ n ih =>
      intro j hj
      rw [pow_succ, Bala49BA.coeff_mul_eq]
      have hterm : ∀ i ∈ Finset.range (j + 1),
          PowerSeries.coeff i (((1 : PowerSeries ℚ) - PowerSeries.X ^ 6) ^ n) *
            PowerSeries.coeff (j - i) ((1 : PowerSeries ℚ) - PowerSeries.X ^ 6) =
          if i = 0 ∧ j = 0 then 1 else 0 := by
        intro i hi
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i (by omega), Bala49BA.coeff_one_sub_X_pow 6 (j - i) (by omega)]
        by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
  exact hgen 30 k hk

private lemma Bala49BA.coeff_one_sub_X5_pow25 (k : ℕ) (hk : k ≤ 5) :
    PowerSeries.coeff k (((1 : PowerSeries ℚ) - PowerSeries.X ^ 5) ^ 25) =
      if k = 0 then 1 else if k = 5 then -25 else 0 := by
  have hgen : ∀ n : ℕ, ∀ j ≤ 5,
      PowerSeries.coeff j (((1 : PowerSeries ℚ) - PowerSeries.X ^ 5) ^ n) =
        if j = 0 then 1 else if j = 5 then -(n : ℚ) else 0 := by
    intro n
    induction n with
    | zero =>
      intro j _
      simp [PowerSeries.coeff_one]
    | succ n ih =>
      intro j hj
      rw [pow_succ, Bala49BA.coeff_mul_eq]
      by_cases hj0 : j = 0
      · subst hj0
        simp [ih 0 (by omega), Bala49BA.coeff_one_sub_X_pow 5 0 (by omega)]
      · by_cases hj5 : j = 5
        · subst hj5
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          rw [ih 0 (by omega), ih 1 (by omega), ih 2 (by omega),
              ih 3 (by omega), ih 4 (by omega), ih 5 (by omega)]
          rw [Bala49BA.coeff_one_sub_X_pow_self 5 (by omega),
              Bala49BA.coeff_one_sub_X_pow 5 4 (by omega),
              Bala49BA.coeff_one_sub_X_pow 5 3 (by omega),
              Bala49BA.coeff_one_sub_X_pow 5 2 (by omega),
              Bala49BA.coeff_one_sub_X_pow 5 1 (by omega),
              Bala49BA.coeff_one_sub_X_pow 5 0 (by omega)]
          simp
        · have hjlt : j < 5 := by omega
          have hterm : ∀ i ∈ Finset.range (j + 1),
              PowerSeries.coeff i (((1 : PowerSeries ℚ) - PowerSeries.X ^ 5) ^ n) *
                PowerSeries.coeff (j - i) ((1 : PowerSeries ℚ) - PowerSeries.X ^ 5) = 0 := by
            intro i hi
            have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [ih i (by omega), Bala49BA.coeff_one_sub_X_pow 5 (j - i) (by omega)]
            by_cases hi0 : i = 0
            · subst hi0; simp [hj0]
            · have hne5 : i ≠ 5 := by omega
              simp [hi0, hne5]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
          simp [hj0, hj5]
  simpa using hgen 25 k hk

private lemma Bala49BA.coeff_one_sub_X_pow5 :
    PowerSeries.coeff 0 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = 1 ∧
    PowerSeries.coeff 1 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = -5 ∧
    PowerSeries.coeff 2 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = 10 ∧
    PowerSeries.coeff 3 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = -10 ∧
    PowerSeries.coeff 4 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = 5 ∧
    PowerSeries.coeff 5 (((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5) = -1 := by
  have h : ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5 =
      1 - PowerSeries.C 5 * PowerSeries.X + PowerSeries.C 10 * PowerSeries.X ^ 2 -
      PowerSeries.C 10 * PowerSeries.X ^ 3 + PowerSeries.C 5 * PowerSeries.X ^ 4 -
      PowerSeries.X ^ 5 := by
    have hC5 : PowerSeries.C (5 : ℚ) = 5 := map_ofNat PowerSeries.C 5
    have hC10 : PowerSeries.C (10 : ℚ) = 10 := map_ofNat PowerSeries.C 10
    rw [hC5, hC10]
    ring
  rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]

private lemma Bala49BA.coeff_geom_0 (m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff 0 (Finset.sum (Finset.range m) (fun i => (PowerSeries.X : PowerSeries ℚ) ^ i)) = 1 := by
  rw [map_sum]
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro i _ hi
    rw [PowerSeries.coeff_X_pow]
    simp [Ne.symm hi]
  · intro h; exact absurd h0 h

private lemma Bala49BA.coeff_geom_1 (m : ℕ) (hm : 1 < m) :
    PowerSeries.coeff 1 (Finset.sum (Finset.range m) (fun i => (PowerSeries.X : PowerSeries ℚ) ^ i)) = 1 := by
  rw [map_sum]
  have h1 : 1 ∈ Finset.range m := Finset.mem_range.mpr hm
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hi
    rw [PowerSeries.coeff_X_pow]
    simp [Ne.symm hi]
  · intro h; exact absurd h1 h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  dsimp only [wishpool_target_prop] at h
  have h5 := h 5 5 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases h5 with ⟨q, hq⟩
  set geom : ℕ → PowerSeries ℚ := fun m =>
    Finset.sum (Finset.range m) (fun i => (PowerSeries.X : PowerSeries ℚ) ^ i)
  set A : PowerSeries ℚ := (geom 6) ^ 6
  set B : PowerSeries ℚ := (geom 5) ^ 5
  set g5 : PowerSeries ℚ := A * B⁻¹
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Bala49BA.coeff_pow_zero,
        Bala49BA.coeff_geom_0 5 (by norm_num)]
    norm_num
  have hBinv : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by rw [hB0]; exact one_ne_zero)
  have hg5B : g5 * B = A := by
    calc g5 * B = A * (B * B⁻¹) := by simp only [g5]; ring
      _ = A * 1 := by rw [hBinv]
      _ = A := mul_one A
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    rw [Bala49BA.coeff_pow_zero, Bala49BA.coeff_geom_0 6 (by norm_num)]; norm_num
  have hB0' : PowerSeries.coeff 0 B = 1 := by
    rw [Bala49BA.coeff_pow_zero, Bala49BA.coeff_geom_0 5 (by norm_num)]; norm_num
  have hpow1 : ∀ f : PowerSeries ℚ, PowerSeries.coeff 0 f = 1 → PowerSeries.coeff 1 f = 1 →
      ∀ n : ℕ, PowerSeries.coeff 0 (f ^ n) = 1 ∧ PowerSeries.coeff 1 (f ^ n) = (n : ℚ) := by
    intro f hf0 hf1 n
    induction n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [Bala49BA.coeff_pow_zero, hf0, one_pow]
      · rw [pow_succ, Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self]
        rw [ih.1, ih.2, hf0, hf1]
        push_cast; ring
  have hA1 : PowerSeries.coeff 1 A = 6 := by
    exact (hpow1 (geom 6) (Bala49BA.coeff_geom_0 6 (by norm_num))
      (Bala49BA.coeff_geom_1 6 (by norm_num)) 6).2
  have hB1 : PowerSeries.coeff 1 B = 5 := by
    exact (hpow1 (geom 5) (Bala49BA.coeff_geom_0 5 (by norm_num))
      (Bala49BA.coeff_geom_1 5 (by norm_num)) 5).2
  have hg5_0 : PowerSeries.coeff 0 g5 = 1 := by
    have h0 := congr_arg (PowerSeries.coeff 0) hg5B
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ] at h0
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self] at h0
    rw [hB0', hA0] at h0
    linarith
  have hg5_1 : PowerSeries.coeff 1 g5 = 1 := by
    have h1 := congr_arg (PowerSeries.coeff 1) hg5B
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ] at h1
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self] at h1
    rw [hg5_0, hB1, hB0', hA1] at h1
    linarith
  set F : PowerSeries ℚ := g5 ^ 5
  set P1 : PowerSeries ℚ := ((1 : PowerSeries ℚ) - PowerSeries.X ^ 5) ^ 25
  set P2 : PowerSeries ℚ := ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5
  set Q : PowerSeries ℚ := P1 * P2
  have hFQ : F * Q = ((1 : PowerSeries ℚ) - PowerSeries.X ^ 6) ^ 30 := by
    have h6 : geom 6 * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ 6 :=
      Bala49BA.geom_mul_one_sub_X 6
    have h5' : geom 5 * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ 5 :=
      Bala49BA.geom_mul_one_sub_X 5
    have hFB : F * B ^ 5 = A ^ 5 := by
      calc F * B ^ 5 = (g5 * B) ^ 5 := (mul_pow g5 B 5).symm
        _ = A ^ 5 := by rw [hg5B]
    have hB1' : B * ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5 = (1 - PowerSeries.X ^ 5) ^ 5 := by
      calc B * ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 5
          = (geom 5 * (1 - PowerSeries.X)) ^ 5 := by simp only [B]; rw [mul_pow]
        _ = (1 - PowerSeries.X ^ 5) ^ 5 := by rw [h5']
    have hA1' : A * ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 6 = (1 - PowerSeries.X ^ 6) ^ 6 := by
      calc A * ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 6
          = (geom 6 * (1 - PowerSeries.X)) ^ 6 := by simp only [A]; rw [mul_pow]
        _ = (1 - PowerSeries.X ^ 6) ^ 6 := by rw [h6]
    calc F * Q
        = F * (((1 - PowerSeries.X ^ 5) ^ 5) ^ 5 * ((1 - PowerSeries.X) ^ 5)) := by
            simp only [Q, P1, P2]; ring
      _ = F * ((B * ((1 - PowerSeries.X) ^ 5)) ^ 5 * ((1 - PowerSeries.X) ^ 5)) := by
            rw [← hB1']
      _ = (F * B ^ 5) * ((1 - PowerSeries.X) ^ 6) ^ 5 := by ring
      _ = A ^ 5 * ((1 - PowerSeries.X) ^ 6) ^ 5 := by rw [hFB]
      _ = (A * ((1 - PowerSeries.X) ^ 6)) ^ 5 := by rw [mul_pow]
      _ = ((1 - PowerSeries.X ^ 6) ^ 6) ^ 5 := by rw [hA1']
      _ = (1 - PowerSeries.X ^ 6) ^ 30 := by ring
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := Bala49BA.coeff_one_sub_X_pow5
  have hQ0 : PowerSeries.coeff 0 Q = 1 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num), hp0]; norm_num
  have hQ1 : PowerSeries.coeff 1 Q = -5 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 1 (by norm_num), hp1, hp0]; norm_num
  have hQ2 : PowerSeries.coeff 2 Q = 10 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 1 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 2 (by norm_num), hp2, hp1, hp0]; norm_num
  have hQ3 : PowerSeries.coeff 3 Q = -10 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 1 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 2 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 3 (by norm_num), hp3, hp2, hp1, hp0]; norm_num
  have hQ4 : PowerSeries.coeff 4 Q = 5 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 1 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 2 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 3 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 4 (by norm_num), hp4, hp3, hp2, hp1, hp0]; norm_num
  have hQ5 : PowerSeries.coeff 5 Q = -26 := by
    rw [show Q = P1 * P2 from rfl, Bala49BA.coeff_mul_eq,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Bala49BA.coeff_one_sub_X5_pow25 0 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 1 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 2 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 3 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 4 (by norm_num),
        Bala49BA.coeff_one_sub_X5_pow25 5 (by norm_num), hp5, hp4, hp3, hp2, hp1, hp0]; norm_num
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    have e := congr_arg (PowerSeries.coeff 0) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 0 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self, ↓reduceIte] at e
    rw [hQ0] at e; linarith
  have hF1 : PowerSeries.coeff 1 F = 5 := by
    have e := congr_arg (PowerSeries.coeff 1) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 1 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      one_ne_zero, ↓reduceIte] at e
    rw [hF0, hQ0, hQ1] at e; linarith
  have hF2 : PowerSeries.coeff 2 F = 15 := by
    have e := congr_arg (PowerSeries.coeff 2) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 2 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at e
    rw [hF0, hF1, hQ0, hQ1, hQ2] at e; linarith
  have hF3 : PowerSeries.coeff 3 F = 35 := by
    have e := congr_arg (PowerSeries.coeff 3) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 3 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at e
    rw [hF0, hF1, hF2, hQ0, hQ1, hQ2, hQ3] at e; linarith
  have hF4 : PowerSeries.coeff 4 F = 70 := by
    have e := congr_arg (PowerSeries.coeff 4) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 4 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at e
    rw [hF0, hF1, hF2, hF3, hQ0, hQ1, hQ2, hQ3, hQ4] at e; linarith
  have hF5 : PowerSeries.coeff 5 F = 151 := by
    have e := congr_arg (PowerSeries.coeff 5) hFQ
    rw [Bala49BA.coeff_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Bala49BA.coeff_one_sub_X6_pow30 5 (by norm_num)] at e
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at e
    rw [hF0, hF1, hF2, hF3, hF4, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5] at e; linarith
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one, one_mul] at hq
  change PowerSeries.coeff 5 F - PowerSeries.coeff 1 g5 = (5 : ℚ) ^ 3 * (q : ℚ) at hq
  rw [hF5, hg5_1] at hq
  have hqZ : (150 : ℤ) = 125 * q := by
    have hq' : ((150 : ℤ) : ℚ) = ((125 * q : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq'
  omega
