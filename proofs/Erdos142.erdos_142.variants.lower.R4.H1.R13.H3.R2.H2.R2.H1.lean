import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2

/-!
# A constant factor is absorbed by an extra power of the logarithm

For `C` real and `δ > 0`, eventually `(log p) ^ δ ≥ C`, hence
`C * p / (log p) ^ (1 + 2δ) ≤ p / (log p) ^ (1 + δ)`.
-/

open Filter Real

namespace OMA

private lemma tendsto_log_rpow_atTop (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) atTop atTop :=
  (tendsto_rpow_atTop hδ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2.H1 := by
  intro C δ hδ
  have htend := OMA.tendsto_log_rpow_atTop δ hδ
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop C, hlog.eventually_ge_atTop 1] with p hC hlog1
  have hlog1' : (1 : ℝ) ≤ Real.log (p : ℝ) := by simpa using hlog1
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hLpos : 0 < Real.log (p : ℝ) := by linarith
  set L := Real.log (p : ℝ) with hL
  have hLdpos : 0 < L ^ δ := Real.rpow_pos_of_pos hLpos δ
  have hYpos : 0 < L ^ (1 + δ) := Real.rpow_pos_of_pos hLpos _
  have hCdiv : C / L ^ δ ≤ 1 := by
    rw [div_le_one hLdpos]
    exact hC
  have hexp : L ^ (1 + 2 * δ) = L ^ δ * L ^ (1 + δ) := by
    have h : (1 + 2 * δ : ℝ) = δ + (1 + δ) := by ring
    rw [h, Real.rpow_add hLpos]
  have hYnonneg : 0 ≤ (p : ℝ) / L ^ (1 + δ) := div_nonneg hp hYpos.le
  calc C * (p : ℝ) / L ^ (1 + 2 * δ)
      = C * (p : ℝ) / (L ^ δ * L ^ (1 + δ)) := by rw [hexp]
    _ = (C / L ^ δ) * ((p : ℝ) / L ^ (1 + δ)) := by
        field_simp
    _ ≤ 1 * ((p : ℝ) / L ^ (1 + δ)) := mul_le_mul_of_nonneg_right hCdiv hYnonneg
    _ = (p : ℝ) / L ^ (1 + δ) := one_mul _
