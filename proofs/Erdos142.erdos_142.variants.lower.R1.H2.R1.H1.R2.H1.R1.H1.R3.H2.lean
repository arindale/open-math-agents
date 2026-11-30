import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3

/-!
# A `3^k`-colouring detecting multiples of `12^k`

We build a colouring `c : ℕ → Fin (3 ^ k)` such that three equally coloured terms
`a, a + t, a + 2 * t` force `12 ^ k ∣ t`.  The first coordinate of `c n` is the value of a
fixed `12`-periodic table at `n`; this table colours `ZMod 12` so that a monochromatic
three-term progression has zero step.  The remaining coordinates inspect the base-`12`
digits of `n`, so that equality of the `j`-th coordinate forces divisibility by `12 ^ (j + 1)`.
-/

namespace OMA

open Finset

/-- The `12`-periodic table: residues `0,1,3,4 ↦ 0`, `2,5,6,9 ↦ 1`, `7,8,10,11 ↦ 2`. -/
def omaTbl : Fin 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]

def omaChiZ (z : ZMod 12) : Fin 3 := omaTbl ⟨z.val, ZMod.val_lt z⟩

def omaChi (n : ℕ) : Fin 3 := omaChiZ (n : ZMod 12)

lemma omaChiZ_key : ∀ A T : ZMod 12,
    omaChiZ A = omaChiZ (A + T) → omaChiZ (A + T) = omaChiZ (A + 2 * T) → T = 0 := by
  decide

lemma omaChi_key (a t : ℕ) (h1 : omaChi a = omaChi (a + t))
    (h2 : omaChi (a + t) = omaChi (a + 2 * t)) : 12 ∣ t := by
  have hA : omaChiZ (a : ZMod 12) = omaChiZ ((a : ZMod 12) + (t : ZMod 12)) := by
    rw [← Nat.cast_add]
    exact h1
  have hB : omaChiZ ((a : ZMod 12) + (t : ZMod 12)) = omaChiZ (((a + 2 * t : ℕ)) : ZMod 12) := by
    rw [← Nat.cast_add]
    exact h2
  have hcast : (((a + 2 * t : ℕ)) : ZMod 12) = (a : ZMod 12) + 2 * (t : ZMod 12) := by
    push_cast
    ring
  rw [hcast] at hB
  have hT : (t : ZMod 12) = 0 := omaChiZ_key (a : ZMod 12) (t : ZMod 12) hA hB
  rwa [ZMod.natCast_eq_zero_iff] at hT

theorem oma_colouring : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k),
    ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  refine ⟨fun n => finFunctionFinEquiv (fun j : Fin k => omaChi (n / 12 ^ (j : ℕ))), ?_⟩
  intro a t h1 h2
  have hfun : (fun j : Fin k => omaChi (a / 12 ^ (j : ℕ))) =
      (fun j : Fin k => omaChi ((a + t) / 12 ^ (j : ℕ))) :=
    Equiv.injective finFunctionFinEquiv h1
  have hfun2 : (fun j : Fin k => omaChi ((a + t) / 12 ^ (j : ℕ))) =
      (fun j : Fin k => omaChi ((a + 2 * t) / 12 ^ (j : ℕ))) :=
    Equiv.injective finFunctionFinEquiv h2
  have hcomp : ∀ j : Fin k,
      omaChi (a / 12 ^ (j : ℕ)) = omaChi ((a + t) / 12 ^ (j : ℕ)) ∧
      omaChi ((a + t) / 12 ^ (j : ℕ)) = omaChi ((a + 2 * t) / 12 ^ (j : ℕ)) := by
    intro j
    exact ⟨congrFun hfun j, congrFun hfun2 j⟩
  have hdiv : ∀ j : ℕ, j ≤ k → 12 ^ j ∣ t := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjlt : j < k := by omega
      obtain ⟨m, hm⟩ := ih (by omega : j ≤ k)
      have e1 : (a + t) / 12 ^ j = a / 12 ^ j + m := by
        rw [hm]
        rw [show a + 12 ^ j * m = a + m * 12 ^ j by ring]
        rw [Nat.add_mul_div_right _ _ (by positivity)]
      have e2 : (a + 2 * t) / 12 ^ j = a / 12 ^ j + 2 * m := by
        rw [hm]
        rw [show a + 2 * (12 ^ j * m) = a + (2 * m) * 12 ^ j by ring]
        rw [Nat.add_mul_div_right _ _ (by positivity)]
      have h1j : omaChi (a / 12 ^ j) = omaChi (a / 12 ^ j + m) := by
        have h := (hcomp ⟨j, hjlt⟩).1
        rw [e1] at h
        exact h
      have h2j : omaChi (a / 12 ^ j + m) = omaChi (a / 12 ^ j + 2 * m) := by
        have h := (hcomp ⟨j, hjlt⟩).2
        rw [e1, e2] at h
        exact h
      obtain ⟨q, hq⟩ := omaChi_key (a / 12 ^ j) m h1j h2j
      refine ⟨q, ?_⟩
      rw [hm, hq, pow_succ]
      ring
  exact hdiv k le_rfl

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3.H2 :=
  OMA.oma_colouring
