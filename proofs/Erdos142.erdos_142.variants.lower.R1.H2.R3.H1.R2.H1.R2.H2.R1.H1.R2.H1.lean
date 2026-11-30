import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2

/-!
# Shift transfer: progression-free subsets of `range N` are bounded by `r k N`

Mapping `x ↦ x + 1` sends a `k`-AP-free subset of `{0, …, N-1}` bijectively onto a
`k`-AP-free subset of `{1, …, N}`; the latter has at most `r k N` elements by definition.
-/

open Finset

namespace OMA

private lemma card_le_maxCard_shift {k N : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (hA : A ⊆ Finset.range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) :
    A.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  let S : Finset ℕ := A.image (fun x : ℕ => x + 1)
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hyA, rfl⟩ := hx
    have hy : y < N := Finset.mem_range.mp (hA hyA)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : S.card = A.card := by
    simp only [S]
    exact Finset.card_image_of_injective _ (fun a b h => by omega)
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    obtain ⟨a, d, hwit⟩ := hAP
    have hcardk : t.encard = (k : ℕ∞) := by
      have := hwit.card
      rwa [ENat.card_coe_set_eq] at this
    have hd : d ≠ 0 := by
      intro hd0
      have hset : t = {a} := by
        rw [hwit.eq]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, rfl⟩
          simp [hd0]
        · intro hx
          subst hx
          exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega : (0:ℕ) < k), by simp [hd0]⟩
      have h1 : t.encard = 1 := by rw [hset, Set.encard_singleton]
      rw [hcardk] at h1
      have hk1 : (1 : ℕ∞) < (k : ℕ∞) := ENat.natCast_lt_natCast.mpr (by omega : 1 < k)
      rw [h1] at hk1
      exact lt_irrefl _ hk1
    have ha_mem : a ∈ t := by
      rw [hwit.eq]
      exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega : (0:ℕ) < k), by simp⟩
    have ha_ge : 1 ≤ a := by
      have ha_S : a ∈ S := Finset.mem_coe.mp (ht ha_mem)
      exact (Finset.mem_Icc.mp (hSsub ha_S)).1
    have hAP_A : ∃ a' d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a' + i * d ∈ A := by
      refine ⟨a - 1, d, Nat.pos_of_ne_zero hd, ?_⟩
      intro i hi
      have hi_mem : a + i • d ∈ t := by
        rw [hwit.eq]
        exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
      have hi_S : a + i • d ∈ S := ht hi_mem
      rw [Finset.mem_image] at hi_S
      obtain ⟨x, hxA, hxeq⟩ := hi_S
      have hsm : i • d = i * d := nsmul_eq_mul i d
      have hx : x = (a - 1) + i * d := by omega
      rw [hx] at hxA
      exact hxA
    exact absurd hAP_A hfree
  have hle : S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
    unfold Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro _ ⟨U, hU, _, rfl⟩
      exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
    · exact ⟨S, hSsub, hSfree, rfl⟩
  calc A.card = S.card := hcard.symm
    _ ≤ Set.IsAPOfLengthFree.maxCard k N := hle

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2.H1 := by
  intro k N hk A hA hfree
  exact OMA.card_le_maxCard_shift hk hA hfree
