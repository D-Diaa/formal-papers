/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.EffectAlgebra.Sequential

/-!
# Orthomodular and Boolean Structure of Sharp Elements in Sequential Effect Algebras

Under standard Lean axioms, this module formalizes Gudder and Greechie's structure theorem for the
sharp skeleton `E_s = QuantumLogic.EffectAlgebra.sharpSet E` of a sequential effect algebra
(*Rep. Math. Phys.* **49** (2002), Theorem 3.4):

1. Orthogonal pairs `(a, b)` of sharp elements are sequentially independent (`SeqIndep a b`),
   have sharp orthosum `osum a b ∈ E_s`, and satisfy `IsLUB {a, b} (osum a b)` in `E`.
   Consequently `QuantumLogic.EffectAlgebra.sharpSet E` forms a sub-effect algebra and an
   orthoalgebra (`QuantumLogic.EffectAlgebra.IsOrthoalgebra` on
   `QuantumLogic.EffectAlgebra.sharpSet E`), satisfying the orthomodular decomposition
   `a ≤ b → b = osum a (odiff b a)` with `odiff b a` as the relative meet `b ∧ a'`.
2. Sequentially independent pairs `(a, b)` of sharp elements have sharp product `sprod a b ∈ E_s`,
   satisfying `IsGLB {a, b} (sprod a b)` in `E`, while `osum a (sprod b a') = (a' ∘ b')'` is
   their least upper bound.
3. Whenever all pairs of sharp elements are sequentially independent (in particular, in every
   commutative sequential effect algebra), `QuantumLogic.EffectAlgebra.sharpSet E` forms a
   `BooleanAlgebra` (`PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpBooleanAlgebra`) with meet
   `a ∘ b` and join `a ⊕ (b ∘ a') = (a' ∘ b')'`.

## Main definitions

* `PaperLib.QuantumLogic.SequentialEffectAlgebra.instZeroSharpSet`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.instOneSharpSet`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpOadd`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.instEffectAlgebraSharpSet`: sub-effect-algebra
  operations and induced `EffectAlgebra` instance on `QuantumLogic.EffectAlgebra.sharpSet E`.
* `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpLattice`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpDistribLattice`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpBooleanAlgebra`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpBooleanAlgebraOfComm`: lattice,
  distributive-lattice, and Boolean-algebra structures on `QuantumLogic.EffectAlgebra.sharpSet E`
  when sharp elements pairwise commute under `sprod`.

## Main results

* `PaperLib.QuantumLogic.SequentialEffectAlgebra.seqIndep_of_isSharp_of_orth`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.isSharp_osum_of_orth`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.isLUB_osum_of_isSharp`: orthogonal closure and
  join property of `E_s`.
* `PaperLib.QuantumLogic.SequentialEffectAlgebra.isSharp_odiff_of_le`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.isGLB_odiff_of_le`: orthomodular relative
  complementation on `E_s`.
* `PaperLib.QuantumLogic.SequentialEffectAlgebra.isSharp_sprod_of_seqIndep`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.isGLB_sprod_of_isSharp_of_seqIndep`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.osum_sprod_ocompl_eq_ocompl_sprod`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.isLUB_ocompl_sprod_ocompl_of_isSharp`: meet and
  join of compatible sharp elements.
* `PaperLib.QuantumLogic.SequentialEffectAlgebra.isOrthoalgebra_sharpSet`: orthoalgebra property
  of `QuantumLogic.EffectAlgebra.sharpSet E`.
* `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_inf_sharpBooleanAlgebra`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_sup_sharpBooleanAlgebra`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_sup_sharpBooleanAlgebra_eq_osum`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_compl_sharpBooleanAlgebra`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_bot_sharpBooleanAlgebra`,
  `PaperLib.QuantumLogic.SequentialEffectAlgebra.coe_top_sharpBooleanAlgebra`: coercion formulas
  for the Boolean operations on `QuantumLogic.EffectAlgebra.sharpSet E`.

## References

* S. Gudder and R. Greechie, *Sequential products on effect algebras*,
  Reports on Mathematical Physics **49** (2002), 87–111 (Theorem 3.4).

## Tags

effect algebra, sequential effect algebra, sharp elements, orthoalgebra, Boolean algebra
-/

public section

open QuantumLogic QuantumLogic.SequentialEffectAlgebra

namespace PaperLib.QuantumLogic.SequentialEffectAlgebra

section SharpClosure

variable {E : Type*} [SequentialEffectAlgebra E]

/-- An orthogonal pair with sharp left factor is sequentially independent
(`a ∈ E_s → a ⊥ b → a ∣ b`). -/
theorem seqIndep_of_isSharp_of_orth {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hab : EffectAlgebra.Orth a b) : SeqIndep a b := by
  rw [seqIndep_iff, sprod_eq_zero_of_isSharp_of_orth ha hab,
    sprod_eq_zero_right_of_isSharp_of_orth ha hab]

/-- If `a, b ∈ E_s` and `a ⊥ b`, then `a ⊕ b ∈ E_s`. -/
theorem isSharp_osum_of_orth {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hab : EffectAlgebra.Orth a b) :
    EffectAlgebra.IsSharp (EffectAlgebra.osum a b) := by
  have hind : SeqIndep a b := seqIndep_of_isSharp_of_orth ha hab
  have ha_sum : SeqIndep a (EffectAlgebra.osum a b) :=
    seqIndep_osum_right hab (seqIndep_refl a) hind
  have hb_sum : SeqIndep b (EffectAlgebra.osum a b) :=
    seqIndep_osum_right hab (seqIndep_symm hind) (seqIndep_refl b)
  have h1 : sprod (EffectAlgebra.osum a b) a = a := by
    rw [← ha_sum, sprod_osum a hab, ← sq_def a, sq_eq_self_of_isSharp ha,
      sprod_eq_zero_of_isSharp_of_orth ha hab, EffectAlgebra.osum_zero]
  have h2 : sprod (EffectAlgebra.osum a b) b = b := by
    rw [← hb_sum, sprod_osum b hab, sprod_eq_zero_right_of_isSharp_of_orth ha hab,
      ← sq_def b, sq_eq_self_of_isSharp hb, EffectAlgebra.zero_osum]
  rw [isSharp_iff_sq_eq_self, sq_def, sprod_osum (EffectAlgebra.osum a b) hab, h1, h2]

/-- If `a, b ∈ E_s` and `a ⊥ b`, then `a ⊕ b` is the least upper bound of `{a, b}` in `E`. -/
theorem isLUB_osum_of_isSharp {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hab : EffectAlgebra.Orth a b) :
    IsLUB {a, b} (EffectAlgebra.osum a b) := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact EffectAlgebra.le_osum_left hab
    · exact EffectAlgebra.le_osum_right hab
  · intro u hu
    have hau : a ≤ u := hu (Set.mem_insert a _)
    have hbu : b ≤ u := hu (Set.mem_insert_of_mem a rfl)
    have hau' : EffectAlgebra.Orth a (EffectAlgebra.ocompl u) :=
      EffectAlgebra.orth_iff_le_ocompl.mpr (by simpa only [EffectAlgebra.ocompl_ocompl] using hau)
    have hbu' : EffectAlgebra.Orth b (EffectAlgebra.ocompl u) :=
      EffectAlgebra.orth_iff_le_ocompl.mpr (by simpa only [EffectAlgebra.ocompl_ocompl] using hbu)
    have ha0 : sprod (EffectAlgebra.ocompl u) a = 0 :=
      sprod_eq_zero_right_of_isSharp_of_orth ha hau'
    have hb0 : sprod (EffectAlgebra.ocompl u) b = 0 :=
      sprod_eq_zero_right_of_isSharp_of_orth hb hbu'
    have hprod0 : sprod (EffectAlgebra.ocompl u) (EffectAlgebra.osum a b) = 0 := by
      rw [sprod_osum (EffectAlgebra.ocompl u) hab, ha0, hb0, EffectAlgebra.osum_zero]
    have hsum0 : sprod (EffectAlgebra.osum a b) (EffectAlgebra.ocompl u) = 0 :=
      sprod_comm_of_eq_zero hprod0
    have horth : EffectAlgebra.Orth (EffectAlgebra.osum a b) (EffectAlgebra.ocompl u) :=
      orth_of_sprod_eq_zero hsum0
    simpa only [EffectAlgebra.ocompl_ocompl] using EffectAlgebra.orth_iff_le_ocompl.mp horth

/-- If `a, b ∈ E_s` and `a ≤ b`, then `b ⊖ a ∈ E_s`. -/
theorem isSharp_odiff_of_le {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hle : a ≤ b) :
    EffectAlgebra.IsSharp (EffectAlgebra.odiff b a) := by
  have horth : EffectAlgebra.Orth a (EffectAlgebra.ocompl b) :=
    EffectAlgebra.orth_iff_le_ocompl.mpr (by simpa only [EffectAlgebra.ocompl_ocompl] using hle)
  have hsum : EffectAlgebra.IsSharp (EffectAlgebra.osum a (EffectAlgebra.ocompl b)) :=
    isSharp_osum_of_orth ha (EffectAlgebra.isSharp_ocompl_iff.mpr hb) horth
  rw [EffectAlgebra.odiff_def]
  exact EffectAlgebra.isSharp_ocompl_iff.mpr hsum

/-- If `a, b ∈ E_s` and `a ≤ b`, then `b ⊖ a` is the greatest lower bound of `{b, a'}` in `E`,
giving the orthomodular identity `b = a ⊕ (b ⊖ a) = a ∨ (b ∧ a')` in `E_s`. -/
theorem isGLB_odiff_of_le {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hle : a ≤ b) :
    IsGLB {b, EffectAlgebra.ocompl a} (EffectAlgebra.odiff b a) := by
  have horth : EffectAlgebra.Orth a (EffectAlgebra.ocompl b) :=
    EffectAlgebra.orth_iff_le_ocompl.mpr (by simpa only [EffectAlgebra.ocompl_ocompl] using hle)
  have hlub : IsLUB {a, EffectAlgebra.ocompl b} (EffectAlgebra.osum a (EffectAlgebra.ocompl b)) :=
    isLUB_osum_of_isSharp ha (EffectAlgebra.isSharp_ocompl_iff.mpr hb) horth
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact EffectAlgebra.odiff_le hle
    · exact EffectAlgebra.orth_iff_le_ocompl_left.mp (EffectAlgebra.orth_odiff hle)
  · intro w hw
    have hwb : w ≤ b := hw (Set.mem_insert b _)
    have hwa' : w ≤ EffectAlgebra.ocompl a := hw (Set.mem_insert_of_mem b rfl)
    have ha_w' : a ≤ EffectAlgebra.ocompl w := by
      simpa only [EffectAlgebra.ocompl_ocompl] using EffectAlgebra.ocompl_antitone hwa'
    have hb'_w' : EffectAlgebra.ocompl b ≤ EffectAlgebra.ocompl w :=
      EffectAlgebra.ocompl_antitone hwb
    have hsup_le : EffectAlgebra.osum a (EffectAlgebra.ocompl b) ≤ EffectAlgebra.ocompl w := by
      refine hlub.2 ?_
      rintro y (rfl | rfl)
      · exact ha_w'
      · exact hb'_w'
    rw [EffectAlgebra.odiff_def]
    simpa only [EffectAlgebra.ocompl_ocompl] using EffectAlgebra.ocompl_antitone hsup_le

/-- If `a, b ∈ E_s` are sequentially independent (`a ∣ b`), then `a ∘ b ∈ E_s`. -/
theorem isSharp_sprod_of_seqIndep {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hab : SeqIndep a b) :
    EffectAlgebra.IsSharp (sprod a b) := by
  have hab_a : SeqIndep a (sprod a b) := seqIndep_sprod_right (seqIndep_refl a) hab
  have hab_b : SeqIndep b (sprod a b) := seqIndep_sprod_right (seqIndep_symm hab) (seqIndep_refl b)
  have h1 : sprod (sprod a b) a = sprod a b := by
    rw [← hab_a, sprod_assoc b (seqIndep_refl a), ← sq_def a, sq_eq_self_of_isSharp ha]
  have h2 : sprod (sprod a b) b = sprod a b := by
    rw [← hab_b, hab, sprod_assoc a (seqIndep_refl b), ← sq_def b, sq_eq_self_of_isSharp hb, ← hab]
  rw [isSharp_iff_sq_eq_self, sq_def, sprod_assoc b (seqIndep_symm hab_a), h1, h2]

/-- If `a ∈ E_s` and `b : E` are sequentially independent (`a ∣ b`), then `a ∘ b` is the greatest
lower bound of `{a, b}` in `E`. -/
theorem isGLB_sprod_of_isSharp_of_seqIndep {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hab : SeqIndep a b) :
    IsGLB {a, b} (sprod a b) := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact sprod_le_left _ _
    · rw [hab]; exact sprod_le_left _ _
  · intro w hw
    have hwa : w ≤ a := hw (Set.mem_insert a _)
    have hwb : w ≤ b := hw (Set.mem_insert_of_mem a rfl)
    have hwa_eq : sprod a w = w := (le_iff_sprod_eq_of_isSharp_left ha).mp hwa
    calc
      w = sprod a w := hwa_eq.symm
      _ ≤ sprod a b := sprod_le_sprod_right a hwb

/-- If `a, b ∈ E_s` satisfy `a ∣ b`, then `a ⊥ (b ∘ a')` and
`a ⊕ (b ∘ a') = (a' ∘ b')'`. -/
theorem osum_sprod_ocompl_eq_ocompl_sprod {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hb : EffectAlgebra.IsSharp b) (hab : SeqIndep a b) :
    EffectAlgebra.Orth a (sprod b (EffectAlgebra.ocompl a)) ∧
      EffectAlgebra.osum a (sprod b (EffectAlgebra.ocompl a)) =
        EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) := by
  -- Step 1: Establish orthogonality `a ⊥ (b ∘ a')` and the LUB/GLB duality bounds.
  have ha' : EffectAlgebra.IsSharp (EffectAlgebra.ocompl a) :=
    EffectAlgebra.isSharp_ocompl_iff.mpr ha
  have hab' : SeqIndep a (EffectAlgebra.ocompl b) := seqIndep_ocompl_right hab
  have ha'b' : SeqIndep (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b) :=
    seqIndep_ocompl_left hab'
  have hba' : SeqIndep b (EffectAlgebra.ocompl a) := seqIndep_ocompl_right (seqIndep_symm hab)
  let d := sprod b (EffectAlgebra.ocompl a)
  have hd_sharp : EffectAlgebra.IsSharp d := isSharp_sprod_of_seqIndep hb ha' hba'
  have had_zero : sprod a d = 0 := by
    dsimp [d]
    rw [sprod_left_comm (EffectAlgebra.ocompl a) hab, isSharp_iff_sprod_ocompl_eq_zero.mp ha,
      sprod_zero]
  have had_orth : EffectAlgebra.Orth a d := orth_of_sprod_eq_zero had_zero
  have had_lub : IsLUB {a, d} (EffectAlgebra.osum a d) :=
    isLUB_osum_of_isSharp ha hd_sharp had_orth
  have hcomp_glb : IsGLB {EffectAlgebra.ocompl a, EffectAlgebra.ocompl b}
      (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) :=
    isGLB_sprod_of_isSharp_of_seqIndep ha' ha'b'
  -- Step 2: Show `a ⊕ (b ∘ a') ≤ (a' ∘ b')'`.
  have ha_le :
      a ≤ EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) := by
    have h := EffectAlgebra.ocompl_antitone (hcomp_glb.1 (Set.mem_insert _ _))
    simpa only [EffectAlgebra.ocompl_ocompl] using h
  have hb_le :
      b ≤ EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) := by
    have h := EffectAlgebra.ocompl_antitone (hcomp_glb.1 (Set.mem_insert_of_mem _ rfl))
    simpa only [EffectAlgebra.ocompl_ocompl] using h
  have hd_le_b : d ≤ b := sprod_le_left b (EffectAlgebra.ocompl a)
  have hsum_le : EffectAlgebra.osum a d ≤
      EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) :=
    had_lub.2 (by
      rintro y (rfl | rfl)
      · exact ha_le
      · exact le_trans hd_le_b hb_le)
  -- Step 3: Show `(a' ∘ b')' ≤ a ⊕ (b ∘ a')` via `b = (b ∘ a) ⊕ (b ∘ a') ≤ a ⊕ d`.
  have hsum_ge_a : a ≤ EffectAlgebra.osum a d := EffectAlgebra.le_osum_left had_orth
  have hsum_ge_b : b ≤ EffectAlgebra.osum a d := by
    have hba_eq : sprod b a ≤ a := by rw [← hab]; exact sprod_le_left a b
    have hsum_b := osum_sprod_ocompl b a
    rw [← hsum_b]
    exact EffectAlgebra.osum_le_osum hba_eq le_rfl had_orth
  have hc_le_a' : EffectAlgebra.ocompl (EffectAlgebra.osum a d) ≤ EffectAlgebra.ocompl a :=
    EffectAlgebra.ocompl_antitone hsum_ge_a
  have hc_le_b' : EffectAlgebra.ocompl (EffectAlgebra.osum a d) ≤ EffectAlgebra.ocompl b :=
    EffectAlgebra.ocompl_antitone hsum_ge_b
  have hc_le_prod : EffectAlgebra.ocompl (EffectAlgebra.osum a d) ≤
      sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b) :=
    hcomp_glb.2 (by
      rintro y (rfl | rfl)
      · exact hc_le_a'
      · exact hc_le_b')
  have hprod_le_sum :
      EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b)) ≤
        EffectAlgebra.osum a d := by
    simpa only [EffectAlgebra.ocompl_ocompl] using EffectAlgebra.ocompl_antitone hc_le_prod
  exact ⟨had_orth, le_antisymm hsum_le hprod_le_sum⟩

/-- If `a ∈ E_s` and `b : E` satisfy `a ∣ b`, then `(a' ∘ b')'` is the least upper bound of
`{a, b}` in `E`. -/
theorem isLUB_ocompl_sprod_ocompl_of_isSharp {a b : E} (ha : EffectAlgebra.IsSharp a)
    (hab : SeqIndep a b) :
    IsLUB {a, b}
      (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b))) := by
  have ha' : EffectAlgebra.IsSharp (EffectAlgebra.ocompl a) :=
    EffectAlgebra.isSharp_ocompl_iff.mpr ha
  have ha'b' : SeqIndep (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b) :=
    seqIndep_ocompl_left (seqIndep_ocompl_right hab)
  have hglb := isGLB_sprod_of_isSharp_of_seqIndep ha' ha'b'
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · simpa only [EffectAlgebra.ocompl_ocompl] using
        EffectAlgebra.ocompl_antitone (hglb.1 (Set.mem_insert _ _))
    · simpa only [EffectAlgebra.ocompl_ocompl] using
        EffectAlgebra.ocompl_antitone (hglb.1 (Set.mem_insert_of_mem _ rfl))
  · intro u hu
    have hcu : EffectAlgebra.ocompl u ≤
        sprod (EffectAlgebra.ocompl a) (EffectAlgebra.ocompl b) := by
      refine hglb.2 ?_
      rintro y (rfl | rfl)
      · exact EffectAlgebra.ocompl_antitone (hu (Set.mem_insert a _))
      · exact EffectAlgebra.ocompl_antitone (hu (Set.mem_insert_of_mem a rfl))
    simpa only [EffectAlgebra.ocompl_ocompl] using EffectAlgebra.ocompl_antitone hcu

end SharpClosure

/-! ### 2. Sub-Effect-Algebra and Orthoalgebra Structure on `EffectAlgebra.sharpSet E` -/

section SharpSubalgebra

variable {E : Type*} [SequentialEffectAlgebra E]

/-- Zero element `0` inside `EffectAlgebra.sharpSet E`. -/
instance instZeroSharpSet : Zero (EffectAlgebra.sharpSet E) :=
  ⟨⟨0, EffectAlgebra.isSharp_zero⟩⟩

/-- Unit element `1` inside `EffectAlgebra.sharpSet E`. -/
instance instOneSharpSet : One (EffectAlgebra.sharpSet E) :=
  ⟨⟨1, EffectAlgebra.isSharp_one⟩⟩

/-- Coercion of `0` from `EffectAlgebra.sharpSet E` to `E`. -/
@[simp, norm_cast, grind =]
theorem coe_zero_sharpSet : ((0 : EffectAlgebra.sharpSet E) : E) = 0 :=
  rfl

/-- Coercion of `1` from `EffectAlgebra.sharpSet E` to `E`. -/
@[simp, norm_cast, grind =]
theorem coe_one_sharpSet : ((1 : EffectAlgebra.sharpSet E) : E) = 1 :=
  rfl

/-- Partial orthogonal sum restricted to sharp elements `EffectAlgebra.sharpSet E`. -/
@[expose]
def sharpOadd (a b : EffectAlgebra.sharpSet E) :
    Option (EffectAlgebra.sharpSet E) :=
  match h : EffectAlgebra.oadd a.1 b.1 with
  | none => none
  | some c =>
    some ⟨c,
      (EffectAlgebra.osum_of_oadd_eq_some h) ▸
        isSharp_osum_of_orth a.2 b.2 (EffectAlgebra.orth_iff_exists.mpr ⟨c, h⟩)⟩

/-- Definitional unfolding of `PaperLib.QuantumLogic.SequentialEffectAlgebra.sharpOadd`. -/
theorem sharpOadd_def (a b : EffectAlgebra.sharpSet E) :
    sharpOadd a b =
      match h : EffectAlgebra.oadd a.1 b.1 with
      | none => none
      | some c =>
        some ⟨c,
          (EffectAlgebra.osum_of_oadd_eq_some h) ▸
            isSharp_osum_of_orth a.2 b.2 (EffectAlgebra.orth_iff_exists.mpr ⟨c, h⟩)⟩ :=
  rfl

/-- Coercion of `sharpOadd a b` to `Option E` agrees with `EffectAlgebra.oadd a.1 b.1`. -/
theorem map_val_sharpOadd (a b : EffectAlgebra.sharpSet E) :
    (sharpOadd a b).map Subtype.val = EffectAlgebra.oadd a.1 b.1 := by
  dsimp [sharpOadd]
  split
  · rename_i h; exact h.symm
  · rename_i c h; exact h.symm

/-- `sharpOadd a b = some c` if and only if `EffectAlgebra.oadd a.1 b.1 = some c.1`. -/
theorem sharpOadd_eq_some_iff {a b c : EffectAlgebra.sharpSet E} :
    sharpOadd a b = some c ↔ EffectAlgebra.oadd a.1 b.1 = some c.1 := by
  constructor
  · intro h
    have hm := congrArg (Option.map Subtype.val) h
    rw [map_val_sharpOadd] at hm
    exact hm
  · intro h
    apply Option.map_injective Subtype.val_injective
    rw [map_val_sharpOadd, h]
    rfl

private lemma map_val_sharpOadd_bind_left (a b c : EffectAlgebra.sharpSet E) :
    ((sharpOadd a b).bind (sharpOadd · c)).map Subtype.val =
      (EffectAlgebra.oadd a.1 b.1).bind (EffectAlgebra.oadd · c.1) := by
  cases h : sharpOadd a b with
  | none =>
    have h1 : EffectAlgebra.oadd a.1 b.1 = none := by
      rw [← map_val_sharpOadd a b, h, Option.map_none]
    rw [Option.bind_none, Option.map_none, h1, Option.bind_none]
  | some ab =>
    have h1 : EffectAlgebra.oadd a.1 b.1 = some ab.1 := sharpOadd_eq_some_iff.mp h
    rw [Option.bind_some, h1, Option.bind_some, map_val_sharpOadd]

private lemma map_val_sharpOadd_bind_right (a b c : EffectAlgebra.sharpSet E) :
    ((sharpOadd b c).bind (sharpOadd a)).map Subtype.val =
      (EffectAlgebra.oadd b.1 c.1).bind (EffectAlgebra.oadd a.1) := by
  cases h : sharpOadd b c with
  | none =>
    have h1 : EffectAlgebra.oadd b.1 c.1 = none := by
      rw [← map_val_sharpOadd b c, h, Option.map_none]
    rw [Option.bind_none, Option.map_none, h1, Option.bind_none]
  | some bc =>
    have h1 : EffectAlgebra.oadd b.1 c.1 = some bc.1 := sharpOadd_eq_some_iff.mp h
    rw [Option.bind_some, h1, Option.bind_some, map_val_sharpOadd]

/-- Sub-effect-algebra structure on `EffectAlgebra.sharpSet E` (Gudder–Greechie Theorem 3.4(i)),
reusing `Subtype.partialOrder` without order diamonds. -/
instance instEffectAlgebraSharpSet : EffectAlgebra (EffectAlgebra.sharpSet E) :=
  EffectAlgebra.ofCoreWithOrder
    sharpOadd
    (fun a ↦ ⟨EffectAlgebra.ocompl a.1, EffectAlgebra.isSharp_ocompl_iff.mpr a.2⟩)
    (fun h ↦ EffectAlgebra.zero_ne_one (congrArg Subtype.val h))
    (fun a b ↦ by
      apply Option.map_injective Subtype.val_injective
      rw [map_val_sharpOadd, map_val_sharpOadd, EffectAlgebra.oadd_comm])
    (fun a b c ↦ by
      apply Option.map_injective Subtype.val_injective
      rw [map_val_sharpOadd_bind_left, map_val_sharpOadd_bind_right,
        EffectAlgebra.oadd_bind_assoc])
    (fun a ↦ sharpOadd_eq_some_iff.mpr (EffectAlgebra.oadd_ocompl a.1))
    (fun {a b} h ↦
      Subtype.ext (EffectAlgebra.eq_ocompl_of_oadd_eq_one (sharpOadd_eq_some_iff.mp h)))
    (fun {a} h ↦ by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      exact Subtype.ext (EffectAlgebra.eq_zero_of_oadd_one_isSome
        (EffectAlgebra.orth_iff_exists.mpr ⟨c.1, sharpOadd_eq_some_iff.mp hc⟩)))
    (fun a b ↦ by
      constructor
      · intro hab
        exact ⟨⟨EffectAlgebra.odiff b.1 a.1, isSharp_odiff_of_le a.2 b.2 hab⟩,
          sharpOadd_eq_some_iff.mpr (EffectAlgebra.oadd_odiff hab)⟩
      · rintro ⟨c, hc⟩
        exact (EffectAlgebra.le_iff_exists_oadd a.1 b.1).mpr
          ⟨c.1, sharpOadd_eq_some_iff.mp hc⟩)

/-- Coercion of `EffectAlgebra.ocompl` on `EffectAlgebra.sharpSet E` to `E`. -/
@[simp, norm_cast, grind =]
theorem coe_ocompl_sharpSet (a : EffectAlgebra.sharpSet E) :
    ((EffectAlgebra.ocompl a : EffectAlgebra.sharpSet E) : E) = EffectAlgebra.ocompl a.1 :=
  rfl

/-- Orthogonality in `EffectAlgebra.sharpSet E` coincides with orthogonality in `E`. -/
@[simp, grind =]
theorem orth_sharpSet_iff {a b : EffectAlgebra.sharpSet E} :
    EffectAlgebra.Orth a b ↔ EffectAlgebra.Orth a.1 b.1 := by
  rw [EffectAlgebra.orth_iff_le_ocompl, EffectAlgebra.orth_iff_le_ocompl]
  rfl

/-- Coercion of `EffectAlgebra.osum` on orthogonal elements of `EffectAlgebra.sharpSet E`. -/
@[simp, norm_cast, grind =]
theorem coe_osum_sharpSet {a b : EffectAlgebra.sharpSet E} (h : EffectAlgebra.Orth a b) :
    ((EffectAlgebra.osum a b : EffectAlgebra.sharpSet E) : E) = EffectAlgebra.osum a.1 b.1 := by
  obtain ⟨c, hc⟩ := EffectAlgebra.orth_iff_exists.mp h
  have h1 := EffectAlgebra.osum_of_oadd_eq_some hc
  have hval : EffectAlgebra.oadd a.1 b.1 = some c.1 :=
    sharpOadd_eq_some_iff.mp hc
  rw [h1]
  exact (EffectAlgebra.osum_of_oadd_eq_some hval).symm

/-- `EffectAlgebra.sharpSet E` is an orthoalgebra (Gudder–Greechie Theorem 3.4(i)): every sharp
element orthogonal to itself is `0`. -/
theorem isOrthoalgebra_sharpSet :
    EffectAlgebra.IsOrthoalgebra (EffectAlgebra.sharpSet E) := by
  rw [EffectAlgebra.isOrthoalgebra_iff_forall_orth_self_eq_zero]
  intro a ha
  rw [orth_sharpSet_iff] at ha
  exact Subtype.ext (EffectAlgebra.eq_zero_of_isSharp_of_orth_self a.2 ha)

end SharpSubalgebra

/-! ### 3. Boolean Algebra Structure under Pairwise Sharp Independence -/

section SharpBoolean

variable {E : Type*} [SequentialEffectAlgebra E]

/-- Closure of `EffectAlgebra.sharpSet E` under sequential products of independent sharp
elements. -/
theorem mem_sharpSet_sprod {a b : EffectAlgebra.sharpSet E} (hab : SeqIndep a.1 b.1) :
    EffectAlgebra.IsSharp (sprod a.1 b.1) :=
  isSharp_sprod_of_seqIndep a.2 b.2 hab

/-- Closure of `EffectAlgebra.sharpSet E` under De Morgan joins `(a' ∘ b')'` of independent sharp
elements. -/
theorem mem_sharpSet_sup {a b : EffectAlgebra.sharpSet E} (hab : SeqIndep a.1 b.1) :
    EffectAlgebra.IsSharp
      (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl b.1))) :=
  EffectAlgebra.isSharp_ocompl_iff.mpr
    (isSharp_sprod_of_seqIndep (EffectAlgebra.isSharp_ocompl_iff.mpr a.2)
      (EffectAlgebra.isSharp_ocompl_iff.mpr b.2)
      (seqIndep_ocompl_left (seqIndep_ocompl_right hab)))

private lemma inf_sup_le_sup_inf_sharpSet
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1)
    (a b c : EffectAlgebra.sharpSet E) :
    sprod a.1
        (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl b.1) (EffectAlgebra.ocompl c.1))) ≤
      EffectAlgebra.ocompl
        (sprod (EffectAlgebra.ocompl (sprod a.1 b.1)) (EffectAlgebra.ocompl (sprod a.1 c.1))) := by
  -- Step 1: Rewrite `b ⊔ c` as `b ⊕ (c ∘ b')` and distribute `a ∘ -`.
  obtain ⟨hbc_orth, hbc_eq⟩ := osum_sprod_ocompl_eq_ocompl_sprod b.2 c.2 (hind b c)
  have hbc_orth' : EffectAlgebra.Orth (sprod a.1 b.1)
      (sprod a.1 (sprod c.1 (EffectAlgebra.ocompl b.1))) :=
    orth_sprod_of_orth a.1 hbc_orth
  have h_lhs :
      sprod a.1
          (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl b.1) (EffectAlgebra.ocompl c.1))) =
        EffectAlgebra.osum (sprod a.1 b.1)
          (sprod a.1 (sprod c.1 (EffectAlgebra.ocompl b.1))) := by
    rw [← hbc_eq, sprod_osum a.1 hbc_orth]
  -- Step 2: Bound both orthogonal summands below `(a ∘ b) ⊔ (a ∘ c)`.
  have h_sub : sprod a.1 (sprod c.1 (EffectAlgebra.ocompl b.1)) ≤ sprod a.1 c.1 :=
    sprod_le_sprod_right a.1 (sprod_le_left c.1 (EffectAlgebra.ocompl b.1))
  have h_rhs_lub :=
    isLUB_ocompl_sprod_ocompl_of_isSharp
      (mem_sharpSet_sprod (hind a b))
      (hind ⟨sprod a.1 b.1, mem_sharpSet_sprod (hind a b)⟩
        ⟨sprod a.1 c.1, mem_sharpSet_sprod (hind a c)⟩)
  have h_left_le : sprod a.1 b.1 ≤
      EffectAlgebra.ocompl
        (sprod (EffectAlgebra.ocompl (sprod a.1 b.1))
          (EffectAlgebra.ocompl (sprod a.1 c.1))) :=
    h_rhs_lub.1 (Set.mem_insert _ _)
  have h_right_le : sprod a.1 c.1 ≤
      EffectAlgebra.ocompl
        (sprod (EffectAlgebra.ocompl (sprod a.1 b.1))
          (EffectAlgebra.ocompl (sprod a.1 c.1))) :=
    h_rhs_lub.1 (Set.mem_insert_of_mem _ rfl)
  -- Step 3: Conclude by the least-upper-bound property of the orthogonal sum.
  let cb' : EffectAlgebra.sharpSet E :=
    ⟨sprod c.1 (EffectAlgebra.ocompl b.1),
      isSharp_sprod_of_seqIndep c.2 (EffectAlgebra.isSharp_ocompl_iff.mpr b.2)
        (seqIndep_ocompl_right (seqIndep_symm (hind b c)))⟩
  have hlub_ab_ac :
      IsLUB {sprod a.1 b.1, sprod a.1 cb'.1}
        (EffectAlgebra.osum (sprod a.1 b.1) (sprod a.1 cb'.1)) :=
    isLUB_osum_of_isSharp (mem_sharpSet_sprod (hind a b))
      (isSharp_sprod_of_seqIndep a.2 cb'.2 (hind a cb')) hbc_orth'
  rw [h_lhs]
  exact hlub_ab_ac.2 (by
    rintro y (rfl | rfl)
    · exact h_left_le
    · exact le_trans h_sub h_right_le)

/-- Lattice structure on `EffectAlgebra.sharpSet E` when all sharp elements are pairwise
sequentially independent, with `a ⊓ b = a ∘ b` and `a ⊔ b = (a' ∘ b')'`. -/
@[expose, instance_reducible]
def sharpLattice (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1) :
    Lattice (EffectAlgebra.sharpSet E) :=
  { __ := (inferInstance : PartialOrder (EffectAlgebra.sharpSet E))
    sup := fun a b ↦
      ⟨EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl b.1)),
        mem_sharpSet_sup (hind a b)⟩
    inf := fun a b ↦ ⟨sprod a.1 b.1, mem_sharpSet_sprod (hind a b)⟩
    le_sup_left := fun a b ↦
      (isLUB_ocompl_sprod_ocompl_of_isSharp a.2 (hind a b)).1 (Set.mem_insert a.1 _)
    le_sup_right := fun a b ↦
      (isLUB_ocompl_sprod_ocompl_of_isSharp a.2 (hind a b)).1 (Set.mem_insert_of_mem a.1 rfl)
    sup_le := fun a b c hac hbc ↦ by
      refine (isLUB_ocompl_sprod_ocompl_of_isSharp a.2 (hind a b)).2 ?_
      rintro y (rfl | rfl)
      · exact hac
      · exact hbc
    inf_le_left := fun a b ↦
      (isGLB_sprod_of_isSharp_of_seqIndep a.2 (hind a b)).1 (Set.mem_insert a.1 _)
    inf_le_right := fun a b ↦
      (isGLB_sprod_of_isSharp_of_seqIndep a.2 (hind a b)).1 (Set.mem_insert_of_mem a.1 rfl)
    le_inf := fun a b c hca hcb ↦ by
      refine (isGLB_sprod_of_isSharp_of_seqIndep b.2 (hind b c)).2 ?_
      rintro y (rfl | rfl)
      · exact hca
      · exact hcb }

/-- When all sharp elements are pairwise sequentially independent, `EffectAlgebra.sharpSet E`
carries a `DistribLattice` structure with `a ⊓ b = a ∘ b` and `a ⊔ b = (a' ∘ b')'`. -/
@[expose, instance_reducible]
def sharpDistribLattice (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1) :
    DistribLattice (EffectAlgebra.sharpSet E) :=
  { __ := sharpLattice hind
    le_sup_inf := fun a b c ↦ by
      let a' : EffectAlgebra.sharpSet E :=
        ⟨EffectAlgebra.ocompl a.1, EffectAlgebra.isSharp_ocompl_iff.mpr a.2⟩
      let b' : EffectAlgebra.sharpSet E :=
        ⟨EffectAlgebra.ocompl b.1, EffectAlgebra.isSharp_ocompl_iff.mpr b.2⟩
      let c' : EffectAlgebra.sharpSet E :=
        ⟨EffectAlgebra.ocompl c.1, EffectAlgebra.isSharp_ocompl_iff.mpr c.2⟩
      have hdual :
          sprod
              (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl b.1)))
              (EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl c.1))) ≤
            EffectAlgebra.ocompl
              (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl (sprod b.1 c.1))) := by
        simpa only [a', b', c', EffectAlgebra.ocompl_ocompl] using
          EffectAlgebra.ocompl_antitone (inf_sup_le_sup_inf_sharpSet hind a' b' c')
      exact hdual }

/-- When all sharp elements are pairwise sequentially independent (Gudder–Greechie
Theorem 3.4(iii)), `EffectAlgebra.sharpSet E` forms a `BooleanAlgebra` with `a ⊓ b = a ∘ b`,
`a ⊔ b = (a' ∘ b')' = a ⊕ (b ∘ a')`, and `aᶜ = a'`, sharing `Subtype.partialOrder` without
diamonds. -/
@[expose, instance_reducible]
def sharpBooleanAlgebra (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1) :
    BooleanAlgebra (EffectAlgebra.sharpSet E) :=
  { toDistribLattice := sharpDistribLattice hind
    bot := 0
    top := 1
    le_top := EffectAlgebra.le_one
    bot_le := EffectAlgebra.zero_le
    compl a := ⟨EffectAlgebra.ocompl a.1, EffectAlgebra.isSharp_ocompl_iff.mpr a.2⟩
    sdiff a b :=
      ⟨sprod a.1 (EffectAlgebra.ocompl b.1),
        isSharp_sprod_of_seqIndep a.2 (EffectAlgebra.isSharp_ocompl_iff.mpr b.2)
          (seqIndep_ocompl_right (hind a b))⟩
    himp a b :=
      ⟨EffectAlgebra.ocompl (sprod a.1 (EffectAlgebra.ocompl b.1)),
        EffectAlgebra.isSharp_ocompl_iff.mpr
          (isSharp_sprod_of_seqIndep a.2 (EffectAlgebra.isSharp_ocompl_iff.mpr b.2)
            (seqIndep_ocompl_right (hind a b)))⟩
    inf_compl_le_bot a := by
      change sprod a.1 (EffectAlgebra.ocompl a.1) ≤ (0 : E)
      rw [isSharp_iff_sprod_ocompl_eq_zero.mp a.2]
    top_le_sup_compl a := by
      change (1 : E) ≤
        EffectAlgebra.ocompl
          (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl (EffectAlgebra.ocompl a.1)))
      rw [isSharp_iff_sprod_ocompl_eq_zero.mp (EffectAlgebra.isSharp_ocompl_iff.mpr a.2),
        EffectAlgebra.ocompl_zero]
    sdiff_eq _ _ := rfl
    himp_eq a b := by
      ext
      change EffectAlgebra.ocompl (sprod a.1 (EffectAlgebra.ocompl b.1)) =
        EffectAlgebra.ocompl
          (sprod (EffectAlgebra.ocompl b.1) (EffectAlgebra.ocompl (EffectAlgebra.ocompl a.1)))
      rw [EffectAlgebra.ocompl_ocompl, seqIndep_ocompl_right (hind a b)] }

/-- Boolean algebra structure on `EffectAlgebra.sharpSet E` for any commutative sequential effect
algebra `E`. -/
@[expose, instance_reducible]
def sharpBooleanAlgebraOfComm (hc : IsCommutative E) :
    BooleanAlgebra (EffectAlgebra.sharpSet E) :=
  sharpBooleanAlgebra fun a b ↦ seqIndep_of_isCommutative hc a.1 b.1

/-- Coercion of the Boolean meet on `EffectAlgebra.sharpSet E` to `sprod` in `E`. -/
@[simp, grind =]
theorem coe_inf_sharpBooleanAlgebra
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1)
    (a b : EffectAlgebra.sharpSet E) :
    (@min (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toMin a b).1 =
      sprod a.1 b.1 :=
  rfl

/-- Coercion of the Boolean join on `EffectAlgebra.sharpSet E` to `(a' ∘ b')'` in `E`. -/
@[simp, grind =]
theorem coe_sup_sharpBooleanAlgebra
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1)
    (a b : EffectAlgebra.sharpSet E) :
    (@max (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toMax a b).1 =
      EffectAlgebra.ocompl (sprod (EffectAlgebra.ocompl a.1) (EffectAlgebra.ocompl b.1)) :=
  rfl

/-- Orthosum formula for the Boolean join on `EffectAlgebra.sharpSet E`:
`(a ⊔ b).1 = a.1 ⊕ (b.1 ∘ a.1')`. -/
theorem coe_sup_sharpBooleanAlgebra_eq_osum
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1)
    (a b : EffectAlgebra.sharpSet E) :
    (@max (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toMax a b).1 =
      EffectAlgebra.osum a.1 (sprod b.1 (EffectAlgebra.ocompl a.1)) :=
  (osum_sprod_ocompl_eq_ocompl_sprod a.2 b.2 (hind a b)).2.symm

/-- Coercion of the Boolean complement on `EffectAlgebra.sharpSet E` to `EffectAlgebra.ocompl`. -/
@[simp, grind =]
theorem coe_compl_sharpBooleanAlgebra
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1)
    (a : EffectAlgebra.sharpSet E) :
    (@compl (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toCompl a).1 =
      EffectAlgebra.ocompl a.1 :=
  rfl

/-- Coercion of the Boolean bottom element `⊥` on `EffectAlgebra.sharpSet E` to `0`. -/
@[simp, grind =]
theorem coe_bot_sharpBooleanAlgebra
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1) :
    (@Bot.bot (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toBot).1 = 0 :=
  rfl

/-- Coercion of the Boolean top element `⊤` on `EffectAlgebra.sharpSet E` to `1`. -/
@[simp, grind =]
theorem coe_top_sharpBooleanAlgebra
    (hind : ∀ a b : EffectAlgebra.sharpSet E, SeqIndep a.1 b.1) :
    (@Top.top (EffectAlgebra.sharpSet E) (sharpBooleanAlgebra hind).toTop).1 = 1 :=
  rfl

example : EffectAlgebra.IsOrthoalgebra (EffectAlgebra.sharpSet (Bool × Bool)) :=
  isOrthoalgebra_sharpSet

example : ∃ (B : BooleanAlgebra (EffectAlgebra.sharpSet (Bool × Bool))),
    (@Bot.bot _ B.toBot : EffectAlgebra.sharpSet (Bool × Bool)) ≠ @Top.top _ B.toTop :=
  ⟨sharpBooleanAlgebraOfComm (fun a b ↦ Prod.ext (Bool.and_comm a.1 b.1) (Bool.and_comm a.2 b.2)),
    fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.1.1) h)⟩

end SharpBoolean

end PaperLib.QuantumLogic.SequentialEffectAlgebra
