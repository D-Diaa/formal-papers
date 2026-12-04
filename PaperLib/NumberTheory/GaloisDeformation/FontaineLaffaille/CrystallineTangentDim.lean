/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fontaine–Laffaille Crystalline Deformation Tangent Space Dimensions

Textbook computation of local Fontaine–Laffaille crystalline deformation tangent spaces and
polarized refinements over char-`p` vector spaces under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Adapted splittings, `Fil^r End(V)`, `dim(End/Fil^0) = ∑_{i<j} h_i h_j` (`n(n-1)/2` regular),
  `ad^0`, adjoint Frobenius `adjPhi`, `Ext^1` extensions, `dim H^1_f = dim H^0 + dim(End/Fil^0)`.
- Involution halving (`U(n)`, `GSp(2g)`, `SO(2g)`), local Euler–Poincaré balance, and `p = 5, 7`
  realizations and counterexamples.
References: Ramakrishna (1993), Clozel–Harris–Taylor (2008 §2.4.1), Böckle (2013). -/

public noncomputable section
open scoped BigOperators
namespace PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille

/-! ### 1. Adapted Filtration Splittings and Block Decomposition Helpers -/
section AdaptedSplittingSection
/-- Coordinate projection `(∀ j, G j) →ₗ[k] G i`. -/
@[expose] def piEval (k : Type*) [CommRing k] {ι : Type*} (G : ι → Type*)
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)] (i : ι) : (∀ j, G j) →ₗ[k] G i :=
  ⟨⟨fun q ↦ q i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Coordinate inclusion `G i →ₗ[k] (∀ j, G j)`. -/
@[expose] def piSingle (k : Type*) [CommRing k] {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)] (i : ι) : G i →ₗ[k] (∀ j, G j) :=
  ⟨⟨fun x ↦ Pi.single i x, fun _ _ ↦ Pi.single_add i _ _⟩, fun _ _ ↦ Pi.single_smul i _ _⟩
theorem sum_piSingle_piEval (k : Type*) [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)] (q : ∀ j, G j) :
    ∑ i : ι, piSingle k G i (piEval k G i q) = q := by
  funext j; simp only [Finset.sum_apply, piSingle, piEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne (Ne.symm hij) _) (by simp)]
  exact Pi.single_eq_same j (q j)
/-- Trace of a block endomorphism on a finite product equals the sum of diagonal block traces. -/
theorem trace_pi_end {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    [∀ j, FiniteDimensional k (G j)] (g : Module.End k (∀ j, G j)) :
    LinearMap.trace k (∀ j, G j) g =
      ∑ i : ι, LinearMap.trace k (G i) ((piEval k G i).comp (g.comp (piSingle k G i))) := by
  conv_lhs => rw [show g = ∑ i : ι, (piSingle k G i).comp ((piEval k G i).comp g) from
    LinearMap.ext fun q ↦ by rw [LinearMap.sum_apply]; exact (sum_piSingle_piEval k G (g q)).symm]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.trace_comp_comm' ((piEval k G i).comp g) (piSingle k G i), LinearMap.comp_assoc]
/-- Adapted splitting `V ≃ₗ[k] ⨁_{j=0}^d gr^{a + j} V` of a bounded decreasing filtration `F`. -/
structure AdaptedSplitting {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (F : DecreasingFiltration k V) (a : ℤ) (d : ℕ) where
  /-- Linear equivalence `V ≃ₗ[k] ∀ j : Fin (d + 1), F.gr (a + j)`. -/
  equiv : V ≃ₗ[k] ∀ j : Fin (d + 1), F.gr (a + j.1)
  /-- Filtration compatibility: `v ∈ Fil^{a + m} V` iff all coordinates `< m` vanish. -/
  mem_fil_iff : ∀ (m : ℕ), m ≤ d + 1 → ∀ v : V,
    v ∈ F.fil (a + m) ↔ ∀ j : Fin (d + 1), j.1 < m → equiv v j = 0
  /-- Graded compatibility: on `v ∈ Fil^{a + j} V`, the `j`-th coordinate is `[v]`. -/
  apply_gr : ∀ (j : Fin (d + 1)) (v : F.fil (a + j.1)), equiv v.1 j = Submodule.Quotient.mk v
/-- Every bounded decreasing filtration over a field `k` admits an adapted splitting. -/
theorem exists_adapted_splitting {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ} (hb : F.HasWeightBounds a (a + d)) :
    Nonempty (AdaptedSplitting F a d) := by
  induction d generalizing V a with
  | zero =>
    let f0 : V →ₗ[k] ∀ j : Fin 1, F.gr (a + j.1) := ⟨⟨fun v j ↦ Submodule.Quotient.mk
      ⟨v, F.mem_of_eq (by simp [Fin.eq_zero j]) (hb.2.1.symm ▸ Submodule.mem_top)⟩,
      fun _ _ ↦ funext fun _ ↦ rfl⟩, fun _ _ ↦ funext fun _ ↦ rfl⟩
    have hbij : Function.Bijective f0 :=
      ⟨(injective_iff_map_eq_zero f0).mpr fun v hv ↦ (Submodule.mem_bot k).mp (hb.2.2 ▸
          (Submodule.Quotient.mk_eq_zero ((F.fil (a + (0 : ℕ) + 1)).comap _)).mp (congrFun hv 0)),
        fun q ↦ let ⟨⟨v, _⟩, hv⟩ := Submodule.Quotient.mk_surjective _ (q 0)
          ⟨v, funext fun j ↦ by rw [Fin.eq_zero j, ← hv]; rfl⟩⟩
    refine ⟨⟨LinearEquiv.ofBijective f0 hbij, fun m hm v ↦ ?_, fun _ _ ↦ rfl⟩⟩; interval_cases m
    · simp only [Nat.cast_zero, add_zero, hb.2.1, Submodule.mem_top, true_iff]; intro j hj; omega
    · rw [show F.fil (a + (1 : ℕ)) = ⊥ by simpa using hb.2.2, Submodule.mem_bot]
      exact ⟨fun hv _ _ ↦ by rw [hv, map_zero]; rfl,
        fun h ↦ hbij.1 (funext fun j ↦ by rw [Fin.eq_zero j, map_zero]; exact h 0 (by omega))⟩
  | succ d ih =>
    let W := F.fil (a + 1); have hbotW : (F.fil (a + (d + 1 : ℕ) + 1)).comap W.subtype = ⊥ :=
      eq_bot_iff.mpr fun ⟨x, _⟩ hx ↦ Subtype.ext ((Submodule.mem_bot k).mp (hb.2.2 ▸ hx))
    let FW : DecreasingFiltration k W := ⟨fun i ↦ (F.fil i).comap W.subtype,
      fun _ _ hij ↦ Submodule.comap_mono (F.antitone hij), ⟨a + 1, by simp [W]⟩,
      ⟨a + (d + 1 : ℕ) + 1, hbotW⟩⟩
    obtain ⟨SW⟩ := ih (⟨by omega, by simp [FW, W], by
      simpa only [FW, show (a + 1) + (d : ℤ) + 1 = a + ((d + 1 : ℕ) : ℤ) + 1 by omega]
        using hbotW⟩ : FW.HasWeightBounds (a + 1) ((a + 1) + d))
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let eCW := Submodule.prodEquivOfIsCompl C W hC.symm
    have heCW_sub : ∀ v : V, ((eCW.symm v).1 : V) - v = -((eCW.symm v).2 : V) := fun v ↦ by
      conv_lhs => arg 2; rw [← eCW.apply_symm_apply v]
      change ((eCW.symm v).1 : V) - (((eCW.symm v).1 : V) + (eCW.symm v).2) = _; abel
    let eC : C →ₗ[k] F.gr a := ⟨⟨fun c ↦ Submodule.Quotient.mk
      ⟨c.1, hb.2.1.symm ▸ Submodule.mem_top⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have heC_inj : Function.Injective eC := (injective_iff_map_eq_zero eC).mpr fun c hc ↦
      Subtype.ext ((Submodule.mem_bot k).mp (hC.symm.inf_eq_bot ▸
        ⟨c.2, (Submodule.Quotient.mk_eq_zero ((F.fil (a + 1)).comap (F.fil a).subtype)).mp hc⟩))
    have heC_surj : Function.Surjective eC := fun q ↦ by
      obtain ⟨⟨v, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; refine ⟨(eCW.symm v).1, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
        AddSubgroupClass.coe_sub, heCW_sub v]; exact Submodule.neg_mem _ (eCW.symm v).2.2
    let gMap : ∀ j : Fin (d + 1), FW.gr ((a + 1) + j.1) →ₗ[k] F.gr (a + j.succ.1) := fun j ↦
      Submodule.mapQ _ _ ⟨⟨fun x ↦ ⟨x.1.1, F.mem_of_eq (by simp [Fin.val_succ]; omega) x.2⟩,
        fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ fun _ hx ↦ F.mem_of_eq (by simp [Fin.val_succ]; omega) hx
    have hgMap_bij : ∀ j : Fin (d + 1), Function.Bijective (gMap j) := fun j ↦
      ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
          obtain ⟨⟨⟨x, _⟩, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact (Submodule.Quotient.mk_eq_zero _).mpr (F.mem_of_eq (by simp [Fin.val_succ]; omega)
            ((Submodule.Quotient.mk_eq_zero
              ((F.fil (a + j.succ.1 + 1)).comap (F.fil (a + j.succ.1)).subtype)).mp hq)),
        fun q ↦ let ⟨⟨x, hx⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q
          ⟨Submodule.Quotient.mk ⟨⟨x, F.antitone (by simp [Fin.val_succ]) hx⟩,
            F.mem_of_eq (by simp [Fin.val_succ]; omega) hx⟩, hq⟩⟩
    have ha0 : a = a + ((0 : Fin (d + 2)).1 : ℤ) := by simp
    have hgrInj : Function.Injective (F.grCast ha0) := fun x y h ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simpa only [DecreasingFiltration.grCast_mkQ] using congrArg (F.grCast ha0.symm) h
    let eFun : V →ₗ[k] ∀ t : Fin (d + 2), F.gr (a + t.1) :=
      ⟨⟨fun v t ↦ Fin.cases (F.grCast ha0 (eC (eCW.symm v).1))
          (fun j ↦ gMap j (SW.equiv (eCW.symm v).2 j)) t,
        fun _ _ ↦ funext fun t ↦ Fin.cases (by simp only [Fin.cases_zero, map_add, Prod.fst_add,
          Pi.add_apply]) (fun _ ↦ by simp only [Fin.cases_succ, map_add, Prod.snd_add,
            Pi.add_apply]) t⟩, fun _ _ ↦ funext fun t ↦ Fin.cases (by simp only [Fin.cases_zero,
          map_smul, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]) (fun _ ↦ by simp only
            [Fin.cases_succ, map_smul, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]) t⟩
    have h0_ap : ∀ v, eFun v 0 = F.grCast ha0 (eC (eCW.symm v).1) := fun _ ↦ rfl
    have hs_ap : ∀ v j, eFun v j.succ = gMap j (SW.equiv (eCW.symm v).2 j) := fun _ _ ↦ rfl
    have he_bij : Function.Bijective eFun := ⟨(injective_iff_map_eq_zero eFun).mpr fun v hv ↦ by
        have hc0 : (eCW.symm v).1 = 0 := heC_inj <| hgrInj <| by
          rw [map_zero, map_zero]; exact congrFun hv 0
        have hw0 : (eCW.symm v).2 = 0 := SW.equiv.injective <| funext fun j ↦ (hgMap_bij j).1 <| by
          rw [map_zero]; exact (hs_ap v j).symm.trans ((congrFun hv j.succ).trans (map_zero _).symm)
        rw [← eCW.apply_symm_apply v, (Prod.ext hc0 hw0 : eCW.symm v = 0), map_zero],
      fun q ↦ by
        obtain ⟨c, hc⟩ := heC_surj (F.grCast ha0.symm (q 0))
        choose wq hwq using fun j : Fin (d + 1) ↦ (hgMap_bij j).2 (q j.succ)
        refine ⟨eCW (c, SW.equiv.symm wq), funext fun t ↦ Fin.cases ?_ (fun j ↦ ?_) t⟩
        · rw [h0_ap, LinearEquiv.symm_apply_apply, hc]
          obtain ⟨_, hq0⟩ := Submodule.Quotient.mk_surjective _ (q 0)
          rw [← hq0, DecreasingFiltration.grCast_mkQ, DecreasingFiltration.grCast_mkQ]
        · rw [hs_ap, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]; exact hwq j⟩
    refine ⟨⟨LinearEquiv.ofBijective eFun he_bij, fun m hm v ↦ ?_, fun t v ↦ ?_⟩⟩
    · cases m with
      | zero => simp only [Nat.cast_zero, add_zero, hb.2.1, Submodule.mem_top, true_iff]; omega
      | succ m =>
        have hc_eq : (eCW.symm v).1 = 0 ↔ eFun v 0 = 0 := by rw [h0_ap]; exact ⟨fun h ↦ by
          rw [h, map_zero, map_zero], fun h ↦ heC_inj (hgrInj (h.trans (map_zero _).symm))⟩
        refine ⟨fun hv t ht ↦ ?_, fun h ↦ ?_⟩
        · have hvW : v ∈ W := F.antitone (by omega) hv
          have heq : eCW.symm v = (0, ⟨v, hvW⟩) := eCW.symm_apply_eq.mpr (by simp [eCW])
          refine Fin.cases (fun _ ↦ hc_eq.mp (congrArg Prod.fst heq)) (fun j hj ↦ ?_) t ht
          change eFun v j.succ = 0; rw [hs_ap, heq, (SW.mem_fil_iff m (by omega) ⟨v, hvW⟩).mp
            (F.mem_of_eq (by omega) hv) j (by simp [Fin.val_succ] at hj; omega), map_zero]
        · have hc0 : (eCW.symm v).1 = 0 := hc_eq.mpr (h 0 (Nat.succ_pos _))
          have hv_eq : ((eCW.symm v).2 : V) = v := by
            have hsum : ((eCW.symm v).1 : V) + (eCW.symm v).2 = v := eCW.apply_symm_apply v
            simpa [hc0] using hsum
          rw [← hv_eq]; exact F.mem_of_eq (by omega) ((SW.mem_fil_iff m (by omega)
            (eCW.symm v).2).mpr fun j hj ↦ (hgMap_bij j).1 <| (hs_ap v j).symm.trans
              ((h j.succ (by simp [Fin.val_succ, hj])).trans (map_zero _).symm))
    · refine Fin.cases (fun v ↦ ?_) (fun j v ↦ ?_) t v
      · change F.grCast ha0 (Submodule.Quotient.mk _) = Submodule.Quotient.mk v
        rw [DecreasingFiltration.grCast_mkQ, Submodule.Quotient.eq, Submodule.mem_comap,
          Submodule.coe_subtype, AddSubgroupClass.coe_sub, heCW_sub v.1]
        exact Submodule.neg_mem _ (F.mem_of_eq (by simp) (eCW.symm v.1).2.2)
      · have hvW : v.1 ∈ W := F.antitone (by simp [Fin.val_succ]) v.2
        have heq : eCW.symm v.1 = (0, ⟨v.1, hvW⟩) := eCW.symm_apply_eq.mpr (by simp [eCW])
        change gMap j (SW.equiv (eCW.symm v.1).2 j) = _; rw [heq]; exact congrArg (gMap j)
          (SW.apply_gr j ⟨⟨v.1, hvW⟩, F.mem_of_eq (by simp [Fin.val_succ]; omega) v.2⟩)
end AdaptedSplittingSection
/-! ### 2. Induced Adjoint Filtration `Fil^r End(V)`, Quotient Dimension Formula & `ad^0` -/
section AdjointFiltrationSection
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
/-- Induced **adjoint filtration** `Fil^r End_R(M) = { f | ∀ j, f(Fil^j M) ≤ Fil^{j + r} M }`. -/
@[expose] def endFil (F : DecreasingFiltration R M) (r : ℤ) : Submodule R (Module.End R M) where
  carrier := { f | ∀ j : ℤ, Submodule.map f (F.fil j) ≤ F.fil (j + r) }
  add_mem' := fun hf hg j _ ⟨x, hx, h⟩ ↦ h ▸ add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)
  zero_mem' := fun _ _ ⟨_, _, h⟩ ↦ h ▸ Submodule.zero_mem _
  smul_mem' := fun c _ hf j _ ⟨x, hx, h⟩ ↦ h ▸ Submodule.smul_mem _ c (hf j ⟨x, hx, rfl⟩)
/-- The **adjoint quotient** `End_R(M) / Fil^0 End_R(M)` of a filtered module. -/
abbrev adQuot (F : DecreasingFiltration R M) : Type _ := Module.End R M ⧸ endFil F 0
theorem mem_endFil_iff (F : DecreasingFiltration R M) (r : ℤ) (f : Module.End R M) :
    f ∈ endFil F r ↔ ∀ j : ℤ, Submodule.map f (F.fil j) ≤ F.fil (j + r) := Iff.rfl
theorem mem_endFil_zero_iff (F : DecreasingFiltration R M) (f : Module.End R M) :
    f ∈ endFil F 0 ↔ IsFilteredMap F F f :=
  ⟨fun hf j ↦ by simpa only [add_zero] using hf j, fun hf j ↦ by simpa only [add_zero] using hf j⟩
theorem endFil_comp_mem (F : DecreasingFiltration R M) {i j : ℤ} {f g : Module.End R M}
    (hf : f ∈ endFil F i) (hg : g ∈ endFil F j) : f.comp g ∈ endFil F (i + j) := fun m ↦ by
  rw [Submodule.map_comp]; exact (Submodule.map_mono (hg m)).trans
    ((hf (m + j)).trans (F.antitone (by omega : m + (i + j) ≤ m + j + i)))
/-- The induced **decreasing filtration** `endDecreasingFiltration F` on `Module.End R M`. -/
@[expose] def endDecreasingFiltration (F : DecreasingFiltration R M) :
    DecreasingFiltration R (Module.End R M) where
  fil := endFil F; antitone _ _ hij _ hf m := (hf m).trans (F.antitone (by omega))
  exhaustive := let ⟨a, ha⟩ := F.exhaustive; let ⟨b, hb⟩ := F.separated
    ⟨a - b, eq_top_iff.mpr fun _ _ j ↦ by
      by_cases hjb : j < b
      · rw [F.fil_eq_top_of_le ha (by omega : j + (a - b) ≤ a)]; exact le_top
      · rw [F.fil_eq_bot_of_ge hb (by omega : b ≤ j), Submodule.map_bot]; exact bot_le⟩
  separated := let ⟨a, ha⟩ := F.exhaustive; let ⟨b, hb⟩ := F.separated
    ⟨b - a, eq_bot_iff.mpr fun f hf ↦ LinearMap.ext fun x ↦ by
      have hx : f x ∈ F.fil (a + (b - a)) := hf a ⟨x, ha.symm ▸ Submodule.mem_top, rfl⟩
      rw [show a + (b - a) = b by omega, hb] at hx; exact (Submodule.mem_bot R).mp hx⟩
theorem endDecreasingFiltration_hasWeightBounds (F : DecreasingFiltration R M) {a b : ℤ}
    (hb : F.HasWeightBounds a b) : (endDecreasingFiltration F).HasWeightBounds (a - b) (b - a) := by
  refine ⟨by have := hb.1; omega, eq_top_iff.mpr fun _ _ j ↦ ?_, eq_bot_iff.mpr fun f hf ↦ ?_⟩
  · by_cases hjb : j ≤ b
    · rw [F.fil_eq_top_of_le hb.2.1 (by omega : j + (a - b) ≤ a)]; exact le_top
    · rw [F.fil_eq_bot_of_ge hb.2.2 (by omega : b + 1 ≤ j), Submodule.map_bot]; exact bot_le
  · refine LinearMap.ext fun x ↦ ?_
    have hx : f x ∈ F.fil (a + (b - a + 1)) := hf a ⟨x, hb.2.1.symm ▸ Submodule.mem_top, rfl⟩
    rw [show a + (b - a + 1) = b + 1 by omega, hb.2.2] at hx; exact (Submodule.mem_bot R).mp hx
section FieldEndQuotient
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
/-- Block-matrix extraction equivalence associated to an adapted splitting `S`. -/
@[expose] def blockEquiv {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ}
    (S : AdaptedSplitting F a d) :
    Module.End k V ≃ₗ[k] (∀ j i : Fin (d + 1), F.gr (a + i.1) →ₗ[k] F.gr (a + j.1)) where
  toFun f j i := (piEval k (fun t : Fin (d + 1) ↦ F.gr (a + t.1)) j).comp
    ((S.equiv.conj f).comp (piSingle k (fun t : Fin (d + 1) ↦ F.gr (a + t.1)) i))
  invFun B := S.equiv.symm.conj ⟨⟨fun q j ↦ ∑ i : Fin (d + 1), B j i (q i),
    fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩,
    fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]⟩
  left_inv f := LinearMap.ext fun v ↦ S.equiv.injective <| funext fun j ↦ by
    let G := fun t : Fin (d + 1) ↦ F.gr (a + t.1)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, piEval]
    conv_rhs => rw [← S.equiv.symm_apply_apply v, (sum_piSingle_piEval k G (S.equiv v)).symm,
      map_sum, map_sum, map_sum, Finset.sum_apply]
    rfl
  right_inv B := funext fun j ↦ funext fun i ↦ LinearMap.ext fun x ↦ by
    let G := fun t : Fin (d + 1) ↦ F.gr (a + t.1)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, piEval,
      piSingle]
    rw [Finset.sum_eq_single i (fun _ _ hti ↦ by rw [Pi.single_eq_of_ne (M := G) hti, map_zero])
      (by simp), Pi.single_eq_same (M := G)]
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ by simp [piEval]
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ LinearMap.ext fun _ ↦ by simp [piEval]
theorem mem_endFil_zero_iff_blockEquiv {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ}
    (hb : F.HasWeightBounds a (a + d)) (S : AdaptedSplitting F a d) (f : Module.End k V) :
    f ∈ endFil F 0 ↔ ∀ j i : Fin (d + 1), j < i → blockEquiv S f j i = 0 := by
  let G := fun t : Fin (d + 1) ↦ F.gr (a + t.1)
  refine ⟨fun hf j i hlt ↦ LinearMap.ext fun x ↦ ?_, fun h j _ ⟨v, hv, hfv⟩ ↦ hfv ▸ ?_⟩
  · have hv : S.equiv.symm (piSingle k G i x) ∈ F.fil (a + i.1) :=
      (S.mem_fil_iff i.1 (by omega) _).mpr fun t ht ↦ by
        rw [LinearEquiv.apply_symm_apply]
        exact Pi.single_eq_of_ne (M := G) (fun heq ↦ by rw [heq] at ht; omega) x
    exact (S.mem_fil_iff i.1 (by omega) _).mp
      (F.mem_of_eq (add_zero _) (hf (a + i.1) ⟨_, hv, rfl⟩)) j hlt
  · rw [add_zero]; by_cases hlt : j ≤ a
    · rw [F.fil_eq_top_of_le hb.2.1 hlt]; trivial
    · by_cases hgt : a + d < j
      · have hv0 : v = 0 := (Submodule.mem_bot k).mp
          ((F.fil_eq_bot_of_ge hb.2.2 (by omega : a + (d : ℤ) + 1 ≤ j)) ▸ hv)
        rw [hv0, map_zero]; exact Submodule.zero_mem _
      · refine F.mem_of_eq (show a + ((j - a).toNat : ℤ) = j by omega)
          ((S.mem_fil_iff (j - a).toNat (by omega) (f v)).mpr fun t ht ↦ ?_)
        have hfv_eq : S.equiv (f v) t = ∑ i : Fin (d + 1), blockEquiv S f t i (S.equiv v i) := by
          conv_lhs => rw [← S.equiv.symm_apply_apply v, (sum_piSingle_piEval k G (S.equiv v)).symm,
            map_sum, map_sum, map_sum, Finset.sum_apply]
          rfl
        rw [hfv_eq]; refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases hi : t < i
        · rw [h t i hi, LinearMap.zero_apply]
        · have : i.1 ≤ t.1 := Nat.le_of_not_lt (fun h' ↦ hi (Fin.lt_def.mpr h'))
          rw [(S.mem_fil_iff (j - a).toNat (by omega) v).mp (F.mem_of_eq (by omega) hv) i
            (by omega), map_zero]
theorem blockEquiv_diag_eq_grMap {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ}
    (S : AdaptedSplitting F a d) {f : Module.End k V} (hf : f ∈ endFil F 0) (i : Fin (d + 1)) :
    blockEquiv S f i i = grMap f ((mem_endFil_zero_iff F f).mp hf) (a + i.1) := by
  let G := fun t : Fin (d + 1) ↦ F.gr (a + t.1)
  refine LinearMap.ext fun q ↦ ?_; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let vi : V := S.equiv.symm (piSingle k G i (Submodule.Quotient.mk x))
  have hdiff : x.1 - vi ∈ F.fil (a + (i.1 + 1 : ℕ)) :=
    (S.mem_fil_iff (i.1 + 1) (by omega) (x.1 - vi)).mpr fun j hj ↦ by
      rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
      change S.equiv x.1 j - Pi.single (M := G) i (Submodule.Quotient.mk x) j = 0
      by_cases hji : j = i
      · subst hji; rw [S.apply_gr j x, Pi.single_eq_same (M := G), sub_self]
      · rw [(S.mem_fil_iff i.1 (by omega) x.1).mp x.2 j (by omega),
          Pi.single_eq_of_ne (M := G) hji, sub_zero]
  have hcoord : S.equiv (f (x.1 - vi)) i = 0 := (S.mem_fil_iff (i.1 + 1) (by omega) _).mp
    (F.mem_of_eq (by omega) (hf (a + (i.1 + 1 : ℕ)) ⟨x.1 - vi, hdiff, rfl⟩)) i (by omega)
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at hcoord
  have hfx : f x.1 ∈ F.fil (a + i.1) := (mem_endFil_zero_iff F f).mp hf (a + i.1) ⟨x.1, x.2, rfl⟩
  exact hcoord.symm.trans (S.apply_gr i ⟨f x.1, hfx⟩)
/-- Projection of `End(V)` onto strictly lower-triangular graded blocks `j < i`. -/
@[expose] def lowerBlockProj {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ}
    (S : AdaptedSplitting F a d) :
    Module.End k V →ₗ[k] ∀ p : { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 },
        F.gr (a + p.1.2.1) →ₗ[k] F.gr (a + p.1.1.1) where
  toFun f p := blockEquiv S f p.1.1 p.1.2; map_add' _ _ := funext fun _ ↦ by rw [map_add]; rfl
  map_smul' _ _ := funext fun _ ↦ by rw [map_smul]; rfl
/-- **Exact adjoint quotient formula**: `dim(End(V) / Fil^0 End(V)) = ∑_{i < j} h_i · h_j`. -/
theorem finrank_end_quot_filZero [FiniteDimensional k V]
    (F : DecreasingFiltration k V) {a b : ℤ} (hb : F.HasWeightBounds a b) :
    Module.finrank k (adQuot F) = ∑ i ∈ Finset.Icc a b,
      ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ i < j), F.hodgeMult i * F.hodgeMult j := by
  let d := (b - a).toNat
  have hbd' : F.HasWeightBounds a (a + d) := (show a + (d : ℤ) = b by have := hb.1; omega) ▸ hb
  obtain ⟨S⟩ := exists_adapted_splitting hbd'
  have hker : LinearMap.ker (lowerBlockProj S) = endFil F 0 := by
    ext f; rw [LinearMap.mem_ker, mem_endFil_zero_iff_blockEquiv hbd' S f]
    exact ⟨fun h j i hij ↦ congrFun h ⟨(j, i), hij⟩, fun h ↦ funext fun ⟨⟨j, i⟩, hij⟩ ↦ h j i hij⟩
  have hsurj : Function.Surjective (lowerBlockProj S) := fun L ↦
    ⟨(blockEquiv S).symm fun j i ↦ if h : j < i then L ⟨(j, i), h⟩ else 0,
      funext fun ⟨⟨j, i⟩, hij⟩ ↦ by
        change blockEquiv S ((blockEquiv S).symm _) j i = L ⟨(j, i), hij⟩
        rw [LinearEquiv.apply_symm_apply]; simp [hij]⟩
  let Q := ∀ p : { p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2 },
    F.gr (a + p.1.2.1) →ₗ[k] F.gr (a + p.1.1.1)
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := k) (V := Module.End k V) (V₂ := Q)
    (lowerBlockProj S)
  have := Submodule.finrank_quotient_add_finrank (endFil F 0)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrk
  have h1 : Module.finrank k (adQuot F) = Module.finrank k Q := by dsimp only [adQuot]; omega
  rw [h1, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun _ _ ↦ (Module.finrank_linearMap k k _ _).trans (mul_comm _ _),
    ← Finset.sum_sigma (Finset.Icc a b) (fun i ↦ (Finset.Icc a b).filter (fun j ↦ i < j))
      (fun q ↦ F.hodgeMult q.1 * F.hodgeMult q.2)]
  exact Finset.sum_bij (fun p _ ↦ ⟨a + p.1.1.1, a + p.1.2.1⟩)
    (fun p _ ↦ by have := p.1.1.2; have := p.1.2.2; have : p.1.1.1 < p.1.2.1 := p.2
                  simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]; omega)
    (fun ⟨⟨a1, b1⟩, _⟩ _ ⟨⟨a2, b2⟩, _⟩ _ h ↦ by
      have ha : a1 = a2 := Fin.ext (by have := congrArg Sigma.fst h; dsimp at this; omega)
      subst ha; have hb' : b1 = b2 := Fin.ext (by
        have := eq_of_heq (Sigma.mk.inj h).2; dsimp at this; omega); subst hb'; rfl)
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hq
      exact ⟨⟨(⟨(q.1 - a).toNat, by omega⟩, ⟨(q.2 - a).toNat, by omega⟩),
        Fin.lt_def.mpr (by dsimp; omega)⟩, Finset.mem_univ _,
        Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))⟩) (fun _ _ ↦ rfl)
/-- **Symmetric square identity**: `2 · dim(End(V) / Fil^0 End(V)) + ∑_i h_i^2 = (dim V)^2`. -/
theorem two_mul_finrank_end_quot_add_sum_sq [FiniteDimensional k V]
    (F : DecreasingFiltration k V) {a b : ℤ} (hb : F.HasWeightBounds a b) :
    2 * Module.finrank k (adQuot F) + ∑ i ∈ Finset.Icc a b, (F.hodgeMult i) ^ 2 =
      (Module.finrank k V) ^ 2 := by
  rw [finrank_end_quot_filZero F hb, show (Module.finrank k V) ^ 2 =
    ∑ i ∈ Finset.Icc a b, ∑ j ∈ Finset.Icc a b, F.hodgeMult i * F.hodgeMult j by
      rw [← F.sum_hodgeMult_eq_finrank hb, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
  have hsplit : ∀ i ∈ Finset.Icc a b, ∑ j ∈ Finset.Icc a b, F.hodgeMult i * F.hodgeMult j =
      (F.hodgeMult i) ^ 2 +
      ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ i < j), F.hodgeMult i * F.hodgeMult j +
      ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ j < i), F.hodgeMult i * F.hodgeMult j := fun i hi ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (fun j ↦ j = i),
      show (Finset.Icc a b).filter (fun j ↦ j = i) = {i} by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨h ▸ hi, h⟩⟩,
      Finset.sum_singleton, sq, ← Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc a b).filter (fun j ↦ j ≠ i)) (fun j ↦ i < j), Finset.filter_filter,
      Finset.filter_filter, show (Finset.Icc a b).filter (fun j ↦ j ≠ i ∧ i < j) =
        (Finset.Icc a b).filter (fun j ↦ i < j) by ext j; simp; omega,
      show (Finset.Icc a b).filter (fun j ↦ j ≠ i ∧ ¬ i < j) =
        (Finset.Icc a b).filter (fun j ↦ j < i) by ext j; simp; omega, add_assoc]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    show ∑ i ∈ Finset.Icc a b, ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ j < i),
        F.hodgeMult i * F.hodgeMult j = ∑ i ∈ Finset.Icc a b,
        ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ i < j), F.hodgeMult i * F.hodgeMult j by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_comm], two_mul]; omega
/-- **Regular distinct-weight specialization**: `dim_k (End(V) / Fil^0 End(V)) = n (n - 1) / 2`. -/
theorem finrank_end_quot_filZero_of_regular [FiniteDimensional k V]
    (F : DecreasingFiltration k V) (hreg : F.IsRegular) :
    Module.finrank k (adQuot F) = Module.finrank k V * (Module.finrank k V - 1) / 2 := by
  obtain ⟨a, d, hb⟩ := F.exists_weightBounds_nat
  have hsq := two_mul_finrank_end_quot_add_sum_sq F hb
  rw [show ∑ i ∈ Finset.Icc a (a + d), (F.hodgeMult i) ^ 2 = Module.finrank k V by
    rw [← F.sum_hodgeMult_eq_finrank hb]; exact Finset.sum_congr rfl fun i _ ↦ by
      have hi := hreg i; interval_cases F.hodgeMult i <;> rfl] at hsq
  have hident : Module.finrank k V * (Module.finrank k V - 1) + Module.finrank k V =
      (Module.finrank k V) ^ 2 := by
    cases Module.finrank k V with | zero => simp | succ _ => simp only [Nat.add_sub_cancel]; ring
  omega
/-- **Equal-weight collapse**: if all Hodge–Tate weights equal `w`, then `dim(End / Fil^0) = 0`. -/
theorem finrank_end_quot_filZero_of_single_weight [FiniteDimensional k V]
    (F : DecreasingFiltration k V) {w : ℤ} (hw : F.hodgeMult w = Module.finrank k V) :
    Module.finrank k (adQuot F) = 0 := by
  obtain ⟨a, d, hb⟩ := F.exists_weightBounds_nat
  have hsq := two_mul_finrank_end_quot_add_sum_sq F hb; by_cases hmem : w ∈ Finset.Icc a (a + d)
  · have hle := Finset.single_le_sum (f := fun i ↦ (F.hodgeMult i) ^ 2)
      (fun _ _ ↦ Nat.zero_le _) hmem; rw [hw] at hle; omega
  · have hfil := F.finrank_fil_eq_add_hodgeMult w
    simp only [Finset.mem_Icc, not_and_or, not_le] at hmem; have h0 : F.hodgeMult w = 0 := by
      rcases hmem with _ | _
      · rw [F.fil_eq_top_of_le hb.2.1 (by omega), F.fil_eq_top_of_le hb.2.1 (by omega)] at hfil
        omega
      · rw [F.fil_eq_bot_of_ge hb.2.2 (by omega), F.fil_eq_bot_of_ge hb.2.2 (by omega)] at hfil
        omega
    rw [show Module.finrank k V = 0 by omega] at hsq; omega
section
variable (k V)
/-- The **traceless endomorphism algebra** `ad^0(V) = sl(V) = ker(tr : End(V) → k)`. -/
@[expose] def slEnd : Submodule k (Module.End k V) := LinearMap.ker (LinearMap.trace k V)
end
/-- Induced `0`-th filtration step `Fil^0 ad^0(V) = ad^0(V) ∩ Fil^0 End(V)` inside `slEnd k V`. -/
@[expose] def endFilZero (F : DecreasingFiltration k V) : Submodule k (slEnd k V) :=
  (endFil F 0).comap (slEnd k V).subtype
/-- The **traceless adjoint quotient** `ad^0(V) / Fil^0 ad^0(V)`. -/
abbrev adZeroQuot (F : DecreasingFiltration k V) : Type _ := slEnd k V ⧸ endFilZero F
theorem trace_eq_sum_blockEquiv_diag [FiniteDimensional k V]
    {F : DecreasingFiltration k V} {a : ℤ} {d : ℕ}
    (S : AdaptedSplitting F a d) (f : Module.End k V) :
    LinearMap.trace k V f =
      ∑ i : Fin (d + 1), LinearMap.trace k (F.gr (a + i.1)) (blockEquiv S f i i) := by
  rw [← LinearMap.trace_conj' f S.equiv]; exact trace_pi_end _ (S.equiv.conj f)
/-- Strictly lower-triangular endomorphisms have trace zero, so `sl(V) + Fil^0 End(V) = End(V)`. -/
theorem slEnd_sup_endFil_zero_eq_top [FiniteDimensional k V] (F : DecreasingFiltration k V) :
    slEnd k V ⊔ endFil F 0 = ⊤ := by
  obtain ⟨a, d, hb⟩ := F.exists_weightBounds_nat; obtain ⟨S⟩ := exists_adapted_splitting hb
  refine eq_top_iff.mpr fun f _ ↦ ?_
  let fLow := (blockEquiv S).symm fun j i ↦ if j < i then blockEquiv S f j i else 0
  let fUp := (blockEquiv S).symm fun j i ↦ if j < i then 0 else blockEquiv S f j i
  rw [← show fLow + fUp = f from (blockEquiv S).injective <| by
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext j; funext i; by_cases h : j < i <;> simp [h]]
  refine Submodule.add_mem_sup ?_ ((mem_endFil_zero_iff_blockEquiv hb S fUp).mpr fun j i hij ↦ by
    change blockEquiv S ((blockEquiv S).symm _) j i = 0; rw [LinearEquiv.apply_symm_apply]
    simp [hij])
  change LinearMap.trace k V fLow = 0; rw [trace_eq_sum_blockEquiv_diag S fLow]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change LinearMap.trace k _ (blockEquiv S ((blockEquiv S).symm _) i i) = 0
  rw [LinearEquiv.apply_symm_apply]; simp
/-- Canonical isomorphism `ad^0(V) / Fil^0 ad^0(V) ≃ₗ[k] End(V) / Fil^0 End(V)`. -/
theorem finrank_slEnd_quot_filZero [FiniteDimensional k V] (F : DecreasingFiltration k V) :
    Module.finrank k (adZeroQuot F) = Module.finrank k (adQuot F) := by
  have hinf : (slEnd k V).comap (slEnd k V).subtype ⊓ (endFil F 0).comap (slEnd k V).subtype =
      endFilZero F := by rw [Submodule.comap_subtype_self, top_inf_eq]; rfl
  rw [((Submodule.quotEquivOfEq _ _ hinf.symm).trans
    (LinearMap.quotientInfEquivSupQuotient (slEnd k V) (endFil F 0))).finrank_eq]
  let qMap := (endFil F 0).mkQ.comp (slEnd k V ⊔ endFil F 0).subtype
  have hker : LinearMap.ker qMap = (endFil F 0).comap (slEnd k V ⊔ endFil F 0).subtype := by
    ext ⟨x, _⟩; simp [qMap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans (qMap.quotKerEquivOfSurjective fun q ↦
    let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q
    ⟨⟨x, (slEnd_sup_endFil_zero_eq_top F).symm ▸ Submodule.mem_top⟩, hx⟩)).finrank_eq
end FieldEndQuotient
end AdjointFiltrationSection
/-! ### 3. Adjoint Frobenius, Self-Extensions `Ext^1`, and `H^1_f` Tangent Dimension Formula -/
section CrystallineH1fSection
variable {p : ℕ} {k : Type*} [Field k] [CharP k p]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
/-- Diagonal graded endomorphism induced by `f ∈ Fil^0 End(M)` on `⨁_j gr^{a + j} M`. -/
@[expose] def grEndMap (M : FilteredPhiMod k p V) (a : ℤ) (d : ℕ)
    (f : endFil M.toDecreasingFiltration 0) :
    Module.End k (∀ j : Fin (d + 1), M.gr (a + j.1)) :=
  ⟨⟨fun q j ↦ grMap f.1 ((mem_endFil_zero_iff _ _).mp f.2) (a + j.1) (q j),
    fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩,
    fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, map_smul, RingHom.id_apply]⟩
/-- **Adjoint divided Frobenius** `φ_0^{End} : Fil^0 End(M) →ₗ[k] End(M)` built via bounds. -/
@[expose] def adjPhiOfBounds (M : FilteredPhiMod k p V) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) :
    endFil M.toDecreasingFiltration 0 →ₗ[k] Module.End k V where
  toFun f := (M.gradedPhiEquiv hb).conj (grEndMap M a d f)
  map_add' f g := LinearMap.ext fun v ↦ by
    change (M.gradedPhiEquiv hb) (grEndMap M a d (f + g) ((M.gradedPhiEquiv hb).symm v)) =
      (M.gradedPhiEquiv hb) (grEndMap M a d f ((M.gradedPhiEquiv hb).symm v)) +
      (M.gradedPhiEquiv hb) (grEndMap M a d g ((M.gradedPhiEquiv hb).symm v))
    rw [← map_add (M.gradedPhiEquiv hb)]; congr 1; funext j
    obtain ⟨_, hx⟩ := Submodule.Quotient.mk_surjective _ ((M.gradedPhiEquiv hb).symm v j)
    change grMap (f.1 + g.1) _ (a + j.1) _ = grMap f.1 _ (a + j.1) _ + grMap g.1 _ (a + j.1) _
    rw [← hx]; rfl
  map_smul' r f := LinearMap.ext fun v ↦ by
    change (M.gradedPhiEquiv hb) (grEndMap M a d (r • f) ((M.gradedPhiEquiv hb).symm v)) =
      r • (M.gradedPhiEquiv hb) (grEndMap M a d f ((M.gradedPhiEquiv hb).symm v))
    rw [← map_smul (M.gradedPhiEquiv hb)]; congr 1; funext j
    obtain ⟨_, hx⟩ := Submodule.Quotient.mk_surjective _ ((M.gradedPhiEquiv hb).symm v j)
    change grMap (r • f.1) _ (a + j.1) _ = r • grMap f.1 _ (a + j.1) _; rw [← hx]; rfl
/-- Canonical **adjoint Frobenius operator** `adjPhi M : Fil^0 End(M) →ₗ[k] End(M)`. -/
@[expose] def adjPhi (M : FilteredPhiMod k p V) :
    endFil M.toDecreasingFiltration 0 →ₗ[k] Module.End k V :=
  adjPhiOfBounds M M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose_spec
private theorem phi_eq_zero_outside_bounds {W : Type*} [AddCommGroup W] [Module k W]
    (M : FilteredPhiMod k p W) {a : ℤ} {d : ℕ}
    (hb : M.HasWeightBounds a (a + d)) {i : ℤ} (hi : ¬ (a ≤ i ∧ i ≤ a + d)) (x : M.fil i) :
    M.phi i x = 0 := by
  by_cases hlt : i < a
  · have hc := M.phi_compat i ⟨x.1, by rw [M.fil_eq_top_of_le hb.2.1 (by omega)]; trivial⟩
    rwa [CharP.cast_eq_zero k p, zero_smul] at hc
  · rw [show x = 0 from Subtype.ext ((Submodule.mem_bot k).mp
      ((M.fil_eq_bot_of_ge hb.2.2 (by omega : a + d + 1 ≤ i)) ▸ x.2)), map_zero]
/-- Universal characterizing identity: `(adjPhi M f)(φ_i x) = φ_i(f x)`. -/
theorem adjPhi_apply_phi (M : FilteredPhiMod k p V) (f : endFil M.toDecreasingFiltration 0)
    (i : ℤ) (x : M.fil i) :
    adjPhi M f (M.phi i x) =
      M.phi i (filteredRestrict f.1 ((mem_endFil_zero_iff _ _).mp f.2) i x) := by
  set a := M.toDecreasingFiltration.exists_weightBounds_nat.choose
  set d := M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose
  set hb := M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose_spec
  by_cases hi : a ≤ i ∧ i ≤ a + d
  · let r : Fin (d + 1) := ⟨(i - a).toNat, by omega⟩
    have hr : a + (r.1 : ℤ) = i := by simp only [r]; omega
    let xr : M.fil (a + r.1) := ⟨x.1, M.mem_of_eq hr.symm x.2⟩
    let q := piSingle k (fun t : Fin (d + 1) ↦ M.gr (a + t.1)) r (Submodule.Quotient.mk xr)
    have hphi : M.phi i x = M.gradedPhiEquiv hb q := by
      rw [FilteredPhiMod.gradedPhiEquiv_apply, Finset.sum_eq_single r
        (fun _ _ hjr ↦ by simp [q, piSingle, Pi.single_eq_of_ne hjr]) (by simp)]
      simp only [q, piSingle, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
        FilteredPhiMod.grPhi_mkQ]; exact M.phi_congr hr.symm x
    rw [show adjPhi M f = (M.gradedPhiEquiv hb).conj (grEndMap M a d f) from rfl, hphi,
      LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      FilteredPhiMod.gradedPhiEquiv_apply, Finset.sum_eq_single r
      (fun _ _ hjr ↦ by simp [grEndMap, q, piSingle, Pi.single_eq_of_ne hjr]) (by simp)]
    simp only [grEndMap, q, piSingle, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    exact M.phi_congr hr (filteredRestrict f.1 ((mem_endFil_zero_iff _ _).mp f.2) (a + r.1) xr)
  · rw [phi_eq_zero_outside_bounds M hb hi x, map_zero, phi_eq_zero_outside_bounds M hb hi _]
private theorem adjPhi_neg (M : FilteredPhiMod k p V) (f : endFil M.toDecreasingFiltration 0) :
    adjPhi M ⟨-f.1, Submodule.neg_mem _ f.2⟩ = -adjPhi M f := M.eq_of_comp_phi fun i x ↦ by
  rw [adjPhi_apply_phi, LinearMap.neg_apply, adjPhi_apply_phi, ← map_neg (M.phi i)]
  exact congrArg (M.phi i) (Subtype.ext rfl)
/-- **Trace invariance of the adjoint Frobenius**: `tr(adjPhi M f) = tr(f)`. -/
theorem trace_adjPhi (M : FilteredPhiMod k p V) (f : endFil M.toDecreasingFiltration 0) :
    LinearMap.trace k V (adjPhi M f) = LinearMap.trace k V f.1 := by
  set a := M.toDecreasingFiltration.exists_weightBounds_nat.choose
  set d := M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose
  set hb := M.toDecreasingFiltration.exists_weightBounds_nat.choose_spec.choose_spec
  obtain ⟨S⟩ := exists_adapted_splitting hb
  rw [show adjPhi M f = (M.gradedPhiEquiv hb).conj (grEndMap M a d f) from rfl,
    LinearMap.trace_conj', trace_pi_end, trace_eq_sum_blockEquiv_diag S f.1]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (LinearMap.trace k (M.gr (a + i.1))) ?_
  rw [blockEquiv_diag_eq_grMap S f.2 i]; exact LinearMap.ext fun _ ↦ by
    simp [piEval, piSingle, grEndMap]; rfl
/-- **Fontaine–Laffaille deformation coboundary** `δ_M : Fil^0 End(M) →ₗ[k] End(M)`. -/
@[expose] def defCoboundary (M : FilteredPhiMod k p V) :
    endFil M.toDecreasingFiltration 0 →ₗ[k] Module.End k V :=
  (endFil M.toDecreasingFiltration 0).subtype - adjPhi M
/-- **Fontaine–Laffaille local crystalline tangent space** `H^1_f(M) = End(M) / im(δ_M)`. -/
abbrev H1f (M : FilteredPhiMod k p V) : Type _ := Module.End k V ⧸ LinearMap.range (defCoboundary M)
/-- Canonical identification `ker(δ_M) ≃ₗ[k] H^0(M) = End_{FL}(M)`. -/
@[expose] def kerDefCoboundaryEquivH0 (M : FilteredPhiMod k p V) :
    LinearMap.ker (defCoboundary M) ≃ₗ[k] FilteredPhiHom.submodule M M where
  toFun f := ⟨f.1.1, (mem_endFil_zero_iff _ _).mp f.1.2, fun i x ↦
    (congrArg (fun g : Module.End k V ↦ g (M.phi i x)) (sub_eq_zero.mp f.2)).trans
      (adjPhi_apply_phi M f.1 i x)⟩
  invFun g := ⟨⟨g.1, (mem_endFil_zero_iff _ _).mpr g.2.1⟩, by
    rw [LinearMap.mem_ker, defCoboundary, LinearMap.sub_apply, sub_eq_zero]
    exact M.eq_of_comp_phi fun i x ↦ by
      change g.1 (M.phi i x) = adjPhi M ⟨g.1, _⟩ (M.phi i x)
      rw [adjPhi_apply_phi]; exact g.2.2 i x⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Divided Frobenius map on a crystalline self-extension `V × V` with cocycle `c : End(V)`. -/
@[expose] def selfExtensionPhi (M : FilteredPhiMod k p V) (c : Module.End k V) (i : ℤ) :
    ↥((M.fil i).prod (M.fil i)) →ₗ[k] V × V :=
  let p1 : ↥((M.fil i).prod (M.fil i)) →ₗ[k] M.fil i :=
    ⟨⟨fun z ↦ ⟨z.1.1, z.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p2 : ↥((M.fil i).prod (M.fil i)) →ₗ[k] M.fil i :=
    ⟨⟨fun z ↦ ⟨z.1.2, z.2.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  ((M.phi i).comp p1 + c.comp ((M.phi i).comp p2)).prod ((M.phi i).comp p2)
/-- **Explicit self-extension `M_c ∈ Ext^1_{FL}(M, M)`** determined by a cocycle `c : End(V)`. -/
@[expose] def selfExtension (M : FilteredPhiMod k p V) (c : Module.End k V) :
    FilteredPhiMod k p (V × V) where
  fil i := (M.fil i).prod (M.fil i); phi i := selfExtensionPhi M c i
  antitone _ _ hij := Submodule.prod_mono (M.antitone hij) (M.antitone hij)
  exhaustive := let ⟨a, ha⟩ := M.exhaustive; ⟨a, by rw [ha, Submodule.prod_top]⟩
  separated := let ⟨b, hb⟩ := M.separated; ⟨b, by rw [hb, Submodule.prod_bot]⟩
  phi_compat i z := by
    rw [CharP.cast_eq_zero k p, zero_smul]
    have h1 := M.phi_compat i ⟨z.1.1, z.2.1⟩; have h2 := M.phi_compat i ⟨z.1.2, z.2.2⟩
    rw [CharP.cast_eq_zero k p, zero_smul] at h1 h2
    exact Prod.ext (by change M.phi i ⟨z.1.1, _⟩ + c (M.phi i ⟨z.1.2, _⟩) = 0
                       rw [h1, h2, map_zero, add_zero]) h2
  admissible := by
    rw [eq_top_iff]; rintro ⟨u, v⟩ _; let S := ⨆ i : ℤ, LinearMap.range (selfExtensionPhi M c i)
    have h1 : (u - c v, (0 : V)) ∈ S := (iSup_le fun i _ ⟨x, hx⟩ ↦ hx ▸ Submodule.mem_iSup_of_mem i
      ⟨⟨(x.1, 0), x.2, Submodule.zero_mem _⟩, Prod.ext
        (by change M.phi i x + c (M.phi i 0) = _; rw [map_zero, map_zero, add_zero]; rfl)
        (show M.phi i 0 = 0 from map_zero _)⟩ :
      (⨆ i : ℤ, LinearMap.range (M.phi i)) ≤ S.comap (LinearMap.inl k V V)) (M.admissible ▸ trivial)
    have h2 : (c v, v) ∈ S := (iSup_le fun i _ ⟨y, hy⟩ ↦ hy ▸ Submodule.mem_iSup_of_mem i
      ⟨⟨(0, y.1), Submodule.zero_mem _, y.2⟩, Prod.ext
        (by change M.phi i 0 + c (M.phi i y) = _; rw [map_zero, zero_add]; rfl) rfl⟩ :
      (⨆ i : ℤ, LinearMap.range (M.phi i)) ≤ S.comap (c.prod LinearMap.id)) (M.admissible ▸ trivial)
    simpa only [Prod.mk_add_mk, sub_add_cancel, zero_add] using Submodule.add_mem S h1 h2
/-- Self-extensions `M_{c₁}` and `M_{c₂}` admit a filtered-`φ` shear iff `c₂ - c₁ ∈ im(δ_M)`. -/
theorem selfExtension_shear_iff (M : FilteredPhiMod k p V) (c₁ c₂ : Module.End k V) :
    (∃ (f : Module.End k V), ∃ (h : FilteredPhiHom (selfExtension M c₁) (selfExtension M c₂)),
        ∀ x y : V, h (x, y) = (x + f y, y)) ↔ c₂ - c₁ ∈ LinearMap.range (defCoboundary M) := by
  refine ⟨fun ⟨f, h, hxy⟩ ↦ ?_, fun ⟨⟨f, hf⟩, hfc⟩ ↦ ?_⟩
  · have hf : f ∈ endFil M.toDecreasingFiltration 0 := fun i _ ⟨y, hy, hfy⟩ ↦ by
      have hm := h.map_fil i ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩
      rw [show h.toLinearMap (0, y) = (f y, y) by simpa using hxy 0 y] at hm
      exact M.mem_of_eq (add_zero i).symm (hfy ▸ hm.1)
    refine ⟨⟨f, hf⟩, M.eq_of_comp_phi fun i y ↦ ?_⟩
    have hphi := congrArg Prod.fst (h.map_phi i ⟨(0, y.1), Submodule.zero_mem _, y.2⟩)
    change (h (M.phi i 0 + c₁ (M.phi i y), M.phi i y)).1 =
      M.phi i ⟨(h (0, y.1)).1, _⟩ + c₂ (M.phi i ⟨(h (0, y.1)).2, _⟩) at hphi
    simp only [hxy, map_zero, zero_add] at hphi
    rw [defCoboundary, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      adjPhi_apply_phi]
    change f (M.phi i y) - M.phi i ⟨f y.1, _⟩ = c₂ (M.phi i y) - c₁ (M.phi i y)
    rw [sub_eq_sub_iff_add_eq_add, add_comm (f _), hphi, add_comm]
  · have hfm : ∀ i y, y ∈ M.fil i → f y ∈ M.fil i := fun i y hy ↦
      M.mem_of_eq (add_zero i) (hf i ⟨y, hy, rfl⟩)
    let σ := (LinearMap.fst k V V + f.comp (LinearMap.snd k V V)).prod (LinearMap.snd k V V)
    refine ⟨f, ⟨σ, fun i _ ⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩ ↦ hz ▸ ⟨add_mem hx (hfm i y hy), hy⟩,
      fun i ⟨⟨x, y⟩, hx, hy⟩ ↦ Prod.ext ?_ rfl⟩, fun _ _ ↦ rfl⟩
    change M.phi i ⟨x, hx⟩ + c₁ (M.phi i ⟨y, hy⟩) + f (M.phi i ⟨y, hy⟩) =
      M.phi i ⟨x + f y, _⟩ + c₂ (M.phi i ⟨y, hy⟩)
    rw [show M.phi i ⟨x + f y, add_mem hx (hfm i y hy)⟩ = M.phi i ⟨x, hx⟩ +
      M.phi i (filteredRestrict f ((mem_endFil_zero_iff _ _).mp hf) i ⟨y, hy⟩) from
      map_add (M.phi i) ⟨x, hx⟩ ⟨f y, hfm i y hy⟩, ← adjPhi_apply_phi M ⟨f, hf⟩ i ⟨y, hy⟩]
    have hpt : f (M.phi i ⟨y, hy⟩) - adjPhi M ⟨f, hf⟩ (M.phi i ⟨y, hy⟩) =
        c₂ (M.phi i ⟨y, hy⟩) - c₁ (M.phi i ⟨y, hy⟩) := by
      simpa only [defCoboundary, LinearMap.sub_apply, Submodule.coe_subtype] using
        LinearMap.congr_fun hfc (M.phi i ⟨y, hy⟩)
    rw [add_assoc, show c₁ (M.phi i ⟨y, hy⟩) + f (M.phi i ⟨y, hy⟩) =
      adjPhi M ⟨f, hf⟩ (M.phi i ⟨y, hy⟩) + c₂ (M.phi i ⟨y, hy⟩) by
        rw [add_comm (c₁ _), sub_eq_sub_iff_add_eq_add.mp hpt, add_comm], ← add_assoc]
/-- **Ramakrishna / CHT Local Tangent Formula**: `dim H^1_f(M) = dim H^0(M) + dim(End / Fil^0)`. -/
theorem finrank_H1f (M : FilteredPhiMod k p V) :
    Module.finrank k (H1f M) = Module.finrank k (FilteredPhiHom.submodule M M) +
      Module.finrank k (adQuot M.toDecreasingFiltration) := by
  have := LinearMap.finrank_range_add_finrank_ker (defCoboundary M)
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range (defCoboundary M))
  have := Submodule.finrank_quotient_add_finrank (endFil M.toDecreasingFiltration 0)
  have := (kerDefCoboundaryEquivH0 M).finrank_eq; dsimp only [H1f, adQuot]; omega
theorem finrank_H1f_eq_sum (M : FilteredPhiMod k p V) {a b : ℤ} (hb : M.HasWeightBounds a b) :
    Module.finrank k (H1f M) = Module.finrank k (FilteredPhiHom.submodule M M) +
        ∑ i ∈ Finset.Icc a b, ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ i < j),
          M.hodgeMult i * M.hodgeMult j :=
  (finrank_H1f M).trans (congrArg _ (finrank_end_quot_filZero M.toDecreasingFiltration hb))
theorem finrank_H1f_of_regular (M : FilteredPhiMod k p V) (hreg : M.IsRegular) :
    Module.finrank k (H1f M) = Module.finrank k (FilteredPhiHom.submodule M M) +
        Module.finrank k V * (Module.finrank k V - 1) / 2 :=
  (finrank_H1f M).trans (congrArg _ (finrank_end_quot_filZero_of_regular _ hreg))
/-- Traceless `H^0` space `H^0(ad^0 M) = End_{FL}(M) ∩ sl(V)`. -/
@[expose] def H0Zero (M : FilteredPhiMod k p V) : Submodule k (slEnd k V) :=
  (FilteredPhiHom.submodule M M).comap (slEnd k V).subtype
/-- Traceless deformation coboundary `δ_M^0 : Fil^0 ad^0(M) →ₗ[k] ad^0(M)`. -/
@[expose] def defCoboundaryZero (M : FilteredPhiMod k p V) :
    endFilZero M.toDecreasingFiltration →ₗ[k] slEnd k V :=
  LinearMap.codRestrict (slEnd k V) ((defCoboundary M).comp
    (⟨⟨fun f ↦ ⟨f.1.1, f.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : _ →ₗ[k] _)) fun f ↦ by
    change LinearMap.trace k V (defCoboundary M ⟨f.1.1, f.2⟩) = 0
    rw [defCoboundary, LinearMap.sub_apply, map_sub, Submodule.coe_subtype, trace_adjPhi, sub_self]
/-- **Traceless local crystalline tangent space** `H^1_f(ad^0 M) = sl(V) / im(δ_M^0)`. -/
abbrev H1fZero (M : FilteredPhiMod k p V) : Type _ :=
  slEnd k V ⧸ LinearMap.range (defCoboundaryZero M)
/-- Canonical identification `ker(δ_M^0) ≃ₗ[k] H^0(ad^0 M)`. -/
@[expose] def kerDefCoboundaryZeroEquivH0Zero (M : FilteredPhiMod k p V) :
    LinearMap.ker (defCoboundaryZero M) ≃ₗ[k] H0Zero M where
  toFun f := ⟨f.1.1, (kerDefCoboundaryEquivH0 M ⟨⟨f.1.1.1, f.1.2⟩, congrArg Subtype.val f.2⟩).2⟩
  invFun g := ⟨⟨g.1, (mem_endFil_zero_iff _ _).mpr g.2.1⟩,
    Subtype.ext ((kerDefCoboundaryEquivH0 M).symm ⟨g.1.1, g.2⟩).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- **Traceless `ad^0` Formula**: `dim H^1_f(ad^0 M) = dim H^0(ad^0 M) + dim(End / Fil^0)`. -/
theorem finrank_H1fZero (M : FilteredPhiMod k p V) :
    Module.finrank k (H1fZero M) =
      Module.finrank k (H0Zero M) + Module.finrank k (adQuot M.toDecreasingFiltration) := by
  have := LinearMap.finrank_range_add_finrank_ker (K := k)
    (V := endFilZero M.toDecreasingFiltration) (V₂ := slEnd k V) (defCoboundaryZero M)
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range (defCoboundaryZero M))
  have := Submodule.finrank_quotient_add_finrank (endFilZero M.toDecreasingFiltration)
  have := (kerDefCoboundaryZeroEquivH0Zero M).finrank_eq
  have hsl := finrank_slEnd_quot_filZero M.toDecreasingFiltration
  dsimp only [H1fZero, adZeroQuot, adQuot] at hsl ⊢; omega
theorem finrank_H1fZero_of_regular (M : FilteredPhiMod k p V) (hreg : M.IsRegular) :
    Module.finrank k (H1fZero M) =
      Module.finrank k (H0Zero M) + Module.finrank k V * (Module.finrank k V - 1) / 2 :=
  (finrank_H1fZero M).trans (congrArg _ (finrank_end_quot_filZero_of_regular _ hreg))
end CrystallineH1fSection
/-! ### 4. Involution Eigenspace Halving: `U(n)`, Symplectic `GSp(2g)` & Orthogonal `SO(2g)` -/
section PolarizedInvolutionSection
section GeneralInvolution
variable {k : Type*} [Field k] {E : Type*} [AddCommGroup E] [Module k E]
/-- The `+1`-eigenspace `ker(τ - id)` of a linear operator `τ : E →ₗ[k] E`. -/
@[expose] def plusSpace (τ : Module.End k E) : Submodule k E := LinearMap.ker (τ - LinearMap.id)
/-- The `-1`-eigenspace `ker(τ + id)` of a linear operator `τ : E →ₗ[k] E`. -/
@[expose] def minusSpace (τ : Module.End k E) : Submodule k E := LinearMap.ker (τ + LinearMap.id)
theorem mem_plusSpace_iff (τ : Module.End k E) (x : E) : x ∈ plusSpace τ ↔ τ x = x := by
  simp [plusSpace, sub_eq_zero]
theorem mem_minusSpace_iff (τ : Module.End k E) (x : E) : x ∈ minusSpace τ ↔ τ x = -x := by
  simp [minusSpace, add_eq_zero_iff_eq_neg]
/-- When `2 ≠ 0` in `k`, an involution `τ` (`τ² = id`) splits `E = E^+ ⊕ E^-`. -/
theorem isCompl_plus_minus {τ : Module.End k E} (hτ : ∀ x, τ (τ x) = x) (h2 : (2 : k) ≠ 0) :
    IsCompl (plusSpace τ) (minusSpace τ) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hp, hm⟩ ↦ (Submodule.mem_bot k).mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · have h2x : (2 : k) • x = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (((mem_plusSpace_iff τ x).mp hp).symm.trans
        ((mem_minusSpace_iff τ x).mp hm))
    exact (smul_eq_zero.mp h2x).resolve_left h2
  · let xp := (2 : k)⁻¹ • (x + τ x); let xm := (2 : k)⁻¹ • (x - τ x)
    have hxp : xp ∈ plusSpace τ := by rw [mem_plusSpace_iff]; simp [xp, hτ, add_comm]
    have hxm : xm ∈ minusSpace τ := by rw [mem_minusSpace_iff]; simp [xm, hτ, ← smul_neg]
    rw [← show xp + xm = x by simp only [xp, xm, ← smul_add, show (x + τ x) + (x - τ x) =
      (2 : k) • x by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ h2, one_smul]]
    exact Submodule.add_mem_sup hxp hxm
/-- Induced involution on a `τ`-invariant subspace `P ≤ E`. -/
@[expose] def restrictInvolution {τ : Module.End k E} {P : Submodule k E}
    (hP : Submodule.map τ P ≤ P) : Module.End k P :=
  LinearMap.restrict τ (p := P) (q := P) fun x hx ↦ hP ⟨x, hx, rfl⟩
/-- Restricted coboundary `δ^+ : P ∩ E^+ →ₗ[k] E^+` for a `τ`-equivariant map `δ : P →ₗ[k] E`. -/
@[expose] def plusCoboundary {τ : Module.End k E} {P : Submodule k E} {δ : P →ₗ[k] E}
    (hP : Submodule.map τ P ≤ P) (hδ : ∀ x : P, τ (δ x) = δ (restrictInvolution hP x)) :
    P.comap (plusSpace τ).subtype →ₗ[k] plusSpace τ :=
  LinearMap.codRestrict (plusSpace τ)
    (δ.comp (⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : _ →ₗ[k] _)) fun x ↦ by
    rw [mem_plusSpace_iff, LinearMap.comp_apply, hδ]; congr 1
    exact Subtype.ext ((mem_plusSpace_iff τ x.1.1).mp x.1.2)
/-- Polarized coboundary formula: `dim(E^+ / im δ^+) = dim(ker δ^+) + dim(E^+ / (P ∩ E^+))`. -/
theorem finrank_plus_coker_eq [FiniteDimensional k E]
    {τ : Module.End k E} {P : Submodule k E} {δ : P →ₗ[k] E}
    (hP : Submodule.map τ P ≤ P) (hδ : ∀ x : P, τ (δ x) = δ (restrictInvolution hP x)) :
    Module.finrank k (plusSpace τ ⧸ LinearMap.range (plusCoboundary hP hδ)) =
      Module.finrank k (LinearMap.ker (plusCoboundary hP hδ)) +
        Module.finrank k (plusSpace τ ⧸ P.comap (plusSpace τ).subtype) := by
  have := LinearMap.finrank_range_add_finrank_ker (plusCoboundary hP hδ)
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range (plusCoboundary hP hδ))
  have := Submodule.finrank_quotient_add_finrank (P.comap (plusSpace τ).subtype); omega
end GeneralInvolution
section ConjugateSelfDualUn
/-- Ambient conjugate-self-dual endomorphism pair `(X, Y) ∈ End(V) × End(V^∨)`. -/
@[ext] structure CsdEnd (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  /-- Component in `End_k(V)`. -/
  fst : Module.End k V
  /-- Component in `End_k(V^∨)`. -/
  snd : Module.End k (Module.Dual k V)
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
instance : AddCommGroup (CsdEnd k V) where
  zero := ⟨0, 0⟩; add x y := ⟨x.1 + y.1, x.2 + y.2⟩; neg x := ⟨-x.1, -x.2⟩
  sub x y := ⟨x.1 - y.1, x.2 - y.2⟩; nsmul n x := ⟨n • x.1, n • x.2⟩
  zsmul n x := ⟨n • x.1, n • x.2⟩; zero_add x := CsdEnd.ext (zero_add x.1) (zero_add x.2)
  add_assoc x y z := CsdEnd.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  add_zero x := CsdEnd.ext (add_zero x.1) (add_zero x.2)
  add_comm x y := CsdEnd.ext (add_comm x.1 y.1) (add_comm x.2 y.2)
  neg_add_cancel x := CsdEnd.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  sub_eq_add_neg x y := CsdEnd.ext (sub_eq_add_neg x.1 y.1) (sub_eq_add_neg x.2 y.2)
  nsmul_zero x := CsdEnd.ext (zero_smul ℕ x.1) (zero_smul ℕ x.2)
  nsmul_succ n x := CsdEnd.ext (succ_nsmul x.1 n) (succ_nsmul x.2 n)
  zsmul_zero' x := CsdEnd.ext (zero_smul ℤ x.1) (zero_smul ℤ x.2)
  zsmul_succ' n x := CsdEnd.ext (SubNegMonoid.zsmul_succ' n x.1) (SubNegMonoid.zsmul_succ' n x.2)
  zsmul_neg' n x := CsdEnd.ext (SubNegMonoid.zsmul_neg' n x.1) (SubNegMonoid.zsmul_neg' n x.2)
instance : Module k (CsdEnd k V) where
  smul r x := ⟨r • x.1, r • x.2⟩; one_smul x := CsdEnd.ext (one_smul k x.1) (one_smul k x.2)
  mul_smul r s x := CsdEnd.ext (mul_smul r s x.1) (mul_smul r s x.2)
  smul_zero r := CsdEnd.ext (smul_zero r) (smul_zero r)
  smul_add r x y := CsdEnd.ext (smul_add r x.1 y.1) (smul_add r x.2 y.2)
  add_smul r s x := CsdEnd.ext (add_smul r s x.1) (add_smul r s x.2)
  zero_smul x := CsdEnd.ext (zero_smul k x.1) (zero_smul k x.2)
section CsdEndDefs
variable (k V)
/-- Linear equivalence `CsdEnd k V ≃ₗ[k] End(V) × End(V^∨)`. -/
@[expose] def csdEndProdEquiv :
    CsdEnd k V ≃ₗ[k] Module.End k V × Module.End k (Module.Dual k V) where
  toFun x := (x.1, x.2); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
variable [FiniteDimensional k V]
/-- **Conjugate-self-dual (`U(n)`) involution** `θ(X, Y) = (-Y^∨, -X^∨)` on `End(V) × End(V^∨)`. -/
@[expose] def csdInvolution : Module.End k (CsdEnd k V) :=
  ⟨⟨fun xy ↦ ⟨-((Module.evalEquiv k V).symm.conj xy.2.dualMap), -xy.1.dualMap⟩,
    fun x y ↦ CsdEnd.ext (LinearMap.ext fun v ↦ (Module.evalEquiv k V).injective <|
      LinearMap.ext fun α ↦ by
        change Module.evalEquiv k V (-((Module.evalEquiv k V).symm.conj (x.2 + y.2).dualMap) v) α =
          Module.evalEquiv k V (-((Module.evalEquiv k V).symm.conj x.2.dualMap) v +
            -((Module.evalEquiv k V).symm.conj y.2.dualMap) v) α
        simp [LinearEquiv.conj_apply]; ring) (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by
        change -(x.1 + y.1).dualMap α v = -(x.1.dualMap α v) + -(y.1.dualMap α v); simp; ring)⟩,
    fun r x ↦ CsdEnd.ext (LinearMap.ext fun v ↦ (Module.evalEquiv k V).injective <|
      LinearMap.ext fun α ↦ by
        change Module.evalEquiv k V (-((Module.evalEquiv k V).symm.conj (r • x.2).dualMap) v) α =
          Module.evalEquiv k V (r • -((Module.evalEquiv k V).symm.conj x.2.dualMap) v) α
        simp [LinearEquiv.conj_apply]) (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by
        change -(r • x.1).dualMap α v = r • -(x.1.dualMap α v); simp)⟩
/-- Canonical isomorphism `End(V) ≃ₗ[k] (End(V) × End(V^∨))^+`, `X ↦ (X, -X^∨)`. -/
@[expose] def csdPlusEquiv : Module.End k V ≃ₗ[k] plusSpace (csdInvolution k V) where
  toFun X := ⟨⟨X, -X.dualMap⟩, by rw [mem_plusSpace_iff]; exact CsdEnd.ext (LinearMap.ext fun v ↦
    (Module.evalEquiv k V).injective <| LinearMap.ext fun α ↦ by
      simp [csdInvolution, LinearEquiv.conj_apply]) rfl⟩
  invFun p := p.1.1; left_inv _ := rfl
  right_inv p := Subtype.ext <| CsdEnd.ext rfl <|
    show -p.1.1.dualMap = p.1.2 from congrArg CsdEnd.snd ((mem_plusSpace_iff _ p.1).mp p.2)
  map_add' x y := Subtype.ext <| CsdEnd.ext rfl (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by
    change -(x + y).dualMap α v = -(x.dualMap α v) + -(y.dualMap α v); simp; ring)
  map_smul' r x := Subtype.ext <| CsdEnd.ext rfl (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by
    change -(r • x).dualMap α v = r • -(x.dualMap α v); simp)
end CsdEndDefs
theorem dualMap_mem_endFil_dual (F : DecreasingFiltration k V) (f : Module.End k V)
    (hf : f ∈ endFil F 0) : f.dualMap ∈ endFil F.dualFiltration 0 := by
  intro i _ ⟨α, hα, hfa⟩; rw [← hfa]; change f.dualMap α ∈ (F.fil (1 - (i + 0))).dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]; intro x hx; exact (Submodule.mem_dualAnnihilator α).mp hα
    (f x) (F.mem_of_eq (by omega) (hf (1 - i) ⟨x, F.mem_of_eq (by omega) hx, rfl⟩))
variable {p : ℕ} [CharP k p] [FiniteDimensional k V]
instance : FiniteDimensional k (CsdEnd k V) :=
  LinearEquiv.finiteDimensional (V := Module.End k V × Module.End k (Module.Dual k V))
    (csdEndProdEquiv k V).symm
theorem csdInvolution_involutive (xy : CsdEnd k V) :
    csdInvolution k V (csdInvolution k V xy) = xy :=
  CsdEnd.ext (LinearMap.ext fun v ↦ (Module.evalEquiv k V).injective <| LinearMap.ext fun α ↦
    by simp [csdInvolution, LinearEquiv.conj_apply])
    (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by simp [csdInvolution, LinearEquiv.conj_apply])
theorem doubleDual_mem_endFil (F : DecreasingFiltration k V) (g : Module.End k (Module.Dual k V))
    (hg : g ∈ endFil F.dualFiltration 0) :
    (Module.evalEquiv k V).symm.conj g.dualMap ∈ endFil F 0 := by
  intro i _ ⟨x, hx, hgx⟩; rw [← hgx, add_zero]
  have hmem : Module.evalEquiv k V ((Module.evalEquiv k V).symm.conj g.dualMap x) ∈
      (F.fil i).dualAnnihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]; intro α hα; have hgα := hg (1 - i) ⟨α, by
      change α ∈ (F.fil (1 - (1 - i))).dualAnnihilator; rwa [show 1 - (1 - i) = i by omega], rfl⟩
    change g α ∈ (F.fil (1 - (1 - i + 0))).dualAnnihilator at hgα
    rw [show 1 - (1 - i + 0) = i by omega] at hgα
    simpa [LinearEquiv.conj_apply] using (Submodule.mem_dualAnnihilator (g α)).mp hgα x hx
  rw [Subspace.dualAnnihilator_dualAnnihilator_eq (F.fil i)] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem; exact ((Module.evalEquiv k V).injective hyx) ▸ hy
/-- Ambient product filtration `Fil^0 End(M) × Fil^0 End(M^∨)`. -/
@[expose] def csdFilZero (M : FilteredPhiMod k p V) : Submodule k (CsdEnd k V) :=
  ((endFil M.toDecreasingFiltration 0).prod (endFil M.dual.toDecreasingFiltration 0)).comap
    (csdEndProdEquiv k V).toLinearMap
/-- Ambient `GL_n × GL_n` quotient `(End(M) × End(M^∨)) / Fil^0` and `U(n)` quotient. -/
abbrev csdAmbientQuot (M : FilteredPhiMod k p V) : Type _ := CsdEnd k V ⧸ csdFilZero M
/-- Conjugate-self-dual `U(n)` quotient `(End(M) × End(M^∨))^+ / Fil^0`. -/
abbrev csdPlusQuot (M : FilteredPhiMod k p V) : Type _ :=
  plusSpace (csdInvolution k V) ⧸ (csdFilZero M).comap (plusSpace (csdInvolution k V)).subtype
theorem csdInvolution_maps_filZero (M : FilteredPhiMod k p V) :
    Submodule.map (csdInvolution k V) (csdFilZero M) ≤ csdFilZero M := by
  rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
  exact ⟨Submodule.neg_mem (endFil M.toDecreasingFiltration 0) (doubleDual_mem_endFil _ Y hY),
    Submodule.neg_mem (endFil M.dual.toDecreasingFiltration 0) (dualMap_mem_endFil_dual _ X hX)⟩
theorem adjPhi_dualMap_eq (M : FilteredPhiMod k p V) (X : endFil M.toDecreasingFiltration 0) :
    (adjPhi M X).dualMap =
      adjPhi M.dual ⟨X.1.dualMap, dualMap_mem_endFil_dual M.toDecreasingFiltration X.1 X.2⟩ := by
  let Xd : endFil M.dual.toDecreasingFiltration 0 :=
    ⟨X.1.dualMap, dualMap_mem_endFil_dual _ X.1 X.2⟩
  refine M.dual.eq_of_comp_phi fun i α ↦ M.eq_of_comp_phi fun j x ↦ ?_
  change (M.dual.phi i α) (adjPhi M X (M.phi j x)) = (adjPhi M.dual Xd (M.dual.phi i α)) (M.phi j x)
  rw [adjPhi_apply_phi M X j x, adjPhi_apply_phi M.dual Xd i α,
    M.dual_phi_pairing i j α _, M.dual_phi_pairing i j _ x]; split_ifs <;> rfl
/-- Ambient product coboundary `δ_M × δ_{M^∨}` on `Fil^0 End(M) × Fil^0 End(M^∨)`. -/
@[expose] def csdAmbientCoboundary (M : FilteredPhiMod k p V) : csdFilZero M →ₗ[k] CsdEnd k V :=
  (csdEndProdEquiv k V).symm.toLinearMap.comp (((defCoboundary M).comp
    (⟨⟨fun z ↦ ⟨z.1.1, z.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : csdFilZero M →ₗ[k] _)).prod
  ((defCoboundary M.dual).comp
    (⟨⟨fun z ↦ ⟨z.1.2, z.2.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : csdFilZero M →ₗ[k] _)))
theorem csdInvolution_comm_coboundary (M : FilteredPhiMod k p V) (xy : csdFilZero M) :
    csdInvolution k V (csdAmbientCoboundary M xy) =
      csdAmbientCoboundary M (restrictInvolution (csdInvolution_maps_filZero M) xy) := by
  obtain ⟨⟨X, Y⟩, ⟨hX, hY⟩⟩ := xy; let Xm : endFil M.toDecreasingFiltration 0 := ⟨X, hX⟩
  let Ym : endFil M.dual.toDecreasingFiltration 0 := ⟨Y, hY⟩
  let Xd : endFil M.dual.toDecreasingFiltration 0 := ⟨X.dualMap, dualMap_mem_endFil_dual _ X hX⟩
  let Ydd : endFil M.toDecreasingFiltration 0 :=
    ⟨(Module.evalEquiv k V).symm.conj Y.dualMap, doubleDual_mem_endFil _ Y hY⟩
  have h1 : (Module.evalEquiv k V).symm.conj (adjPhi M.dual Ym).dualMap = adjPhi M Ydd := by
    have hX' := adjPhi_dualMap_eq M Ydd
    rw [show (⟨Ydd.1.dualMap, dualMap_mem_endFil_dual _ Ydd.1 Ydd.2⟩ :
        endFil M.dual.toDecreasingFiltration 0) = Ym from Subtype.ext <|
      LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by simp [Ydd, Ym, LinearEquiv.conj_apply]] at hX'
    rw [← hX']; exact LinearMap.ext fun v ↦ (Module.evalEquiv k V).injective <|
      LinearMap.ext fun α ↦ by simp [LinearEquiv.conj_apply]
  refine CsdEnd.ext (LinearMap.ext fun v ↦ (Module.evalEquiv k V).injective <|
      LinearMap.ext fun α ↦ ?_) (LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ ?_)
  · have hval : adjPhi M.dual Ym α v = α (adjPhi M Ydd v) := by
      simpa [LinearEquiv.conj_apply] using
        LinearMap.congr_fun (congrArg (Module.evalEquiv k V) (LinearMap.congr_fun h1 v)) α
    change Module.evalEquiv k V (-((Module.evalEquiv k V).symm.conj
        (Y - adjPhi M.dual Ym).dualMap) v) α = Module.evalEquiv k V (-Ydd.1 v -
          adjPhi M ⟨-Ydd.1, Submodule.neg_mem (endFil M.toDecreasingFiltration 0) Ydd.2⟩ v) α
    rw [adjPhi_neg M Ydd, show Module.evalEquiv k V (-((Module.evalEquiv k V).symm.conj
        (Y - adjPhi M.dual Ym).dualMap) v) α = -(Y α v - adjPhi M.dual Ym α v) by
          simp [LinearEquiv.conj_apply], show Module.evalEquiv k V (-Ydd.1 v - (-adjPhi M Ydd) v) α
        = -(Y α v) + α (adjPhi M Ydd v) by simp [Ydd, LinearEquiv.conj_apply], ← hval]; ring
  · have h2 := LinearMap.congr_fun (LinearMap.congr_fun (adjPhi_dualMap_eq M Xm) α) v
    have hXd_neg := Submodule.neg_mem (endFil M.dual.toDecreasingFiltration 0) Xd.2
    change -(X - adjPhi M Xm).dualMap α v = (-Xd.1 - adjPhi M.dual ⟨-Xd.1, hXd_neg⟩) α v
    rw [adjPhi_neg M.dual Xd]; simp only [Xd, LinearMap.neg_apply, LinearMap.sub_apply,
      LinearMap.dualMap_apply, map_sub] at h2 ⊢; rw [← h2]; ring
/-- **Ambient `GL_n × GL_n` quotient dimension**: doubles `dim(End(M) / Fil^0 End(M))`. -/
theorem finrank_csdAmbient_quot_filZero (M : FilteredPhiMod k p V) :
    Module.finrank k (csdAmbientQuot M) =
      2 * Module.finrank k (adQuot M.toDecreasingFiltration) := by
  obtain ⟨a, d, hb⟩ := M.toDecreasingFiltration.exists_weightBounds_nat
  have h1 := Submodule.finrank_quotient_add_finrank (csdFilZero M)
  have := Submodule.finrank_quotient_add_finrank (endFil M.toDecreasingFiltration 0)
  have := Submodule.finrank_quotient_add_finrank (endFil M.dual.toDecreasingFiltration 0)
  have hsq1 := two_mul_finrank_end_quot_add_sum_sq M.toDecreasingFiltration hb
  have hsq2 := two_mul_finrank_end_quot_add_sum_sq M.dual.toDecreasingFiltration
    (M.toDecreasingFiltration.dualFiltration_hasWeightBounds hb)
  rw [Subspace.dual_finrank_eq, show ∑ j ∈ Finset.Icc (-(a + d)) (-a), (M.dual.hodgeMult j) ^ 2 =
    ∑ i ∈ Finset.Icc a (a + d), (M.hodgeMult i) ^ 2 from Finset.sum_bij (fun j _ ↦ -j)
      (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨-i, by simp only [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
      fun j _ ↦ by rw [M.dual_hodgeMult]] at hsq2
  let fst : csdFilZero M →ₗ[k] endFil M.toDecreasingFiltration 0 :=
    ⟨⟨fun z ↦ ⟨z.1.1, z.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hfst := LinearMap.finrank_range_add_finrank_ker (K := k) (V := csdFilZero M)
    (V₂ := endFil M.toDecreasingFiltration 0) fst
  have hsurj : Function.Surjective fst := fun x ↦ ⟨⟨⟨x.1, 0⟩, x.2, Submodule.zero_mem _⟩, rfl⟩
  have hker : LinearMap.ker fst ≃ₗ[k] endFil M.dual.toDecreasingFiltration 0 :=
    { toFun := fun z ↦ ⟨z.1.1.2, z.1.2.2⟩
      invFun := fun y ↦ ⟨⟨⟨0, y.1⟩, Submodule.zero_mem _, y.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, hz⟩ ↦ Subtype.ext <| Subtype.ext <|
        CsdEnd.ext (congrArg Subtype.val hz).symm rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker.finrank_eq] at hfst
  rw [(csdEndProdEquiv k V).finrank_eq, Module.finrank_prod] at h1
  dsimp only [csdAmbientQuot, adQuot] at hsq1 hsq2 ⊢; omega
/-- **Exact `U(n)` halving**: `dim((End(M) × End(M^∨))^+ / Fil^0) = dim(End(M) / Fil^0)`. -/
theorem finrank_csdPlus_quot_filZero (M : FilteredPhiMod k p V) :
    Module.finrank k (csdPlusQuot M) = Module.finrank k (adQuot M.toDecreasingFiltration) := by
  let qMap := ((csdFilZero M).comap (plusSpace (csdInvolution k V)).subtype).mkQ.comp
    (csdPlusEquiv k V).toLinearMap
  have hker : LinearMap.ker qMap = endFil M.toDecreasingFiltration 0 := by
    ext X; simp only [qMap, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    exact ⟨fun h ↦ h.1, fun hX ↦ ⟨hX, Submodule.neg_mem (endFil M.dual.toDecreasingFiltration 0)
      (dualMap_mem_endFil_dual M.toDecreasingFiltration X hX)⟩⟩
  have hsurj : Function.Surjective qMap := fun q ↦
    let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ q
    ⟨(csdPlusEquiv k V).symm y, by simpa [qMap] using hy⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := k) (V := Module.End k V)
    (V₂ := csdPlusQuot M) qMap
  have := Submodule.finrank_quotient_add_finrank (endFil M.toDecreasingFiltration 0)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrk; dsimp only [adQuot]; omega
/-- **`U(n)` `H^1_f` formula**: `dim H^1_{f, U(n)} = dim H^0_{U(n)} + dim(End / Fil^0)`. -/
theorem finrank_H1f_csd (M : FilteredPhiMod k p V) :
    Module.finrank k (plusSpace (csdInvolution k V) ⧸
        LinearMap.range (plusCoboundary (csdInvolution_maps_filZero M)
          (csdInvolution_comm_coboundary M))) =
      Module.finrank k (LinearMap.ker (plusCoboundary (csdInvolution_maps_filZero M)
        (csdInvolution_comm_coboundary M))) +
        Module.finrank k (adQuot M.toDecreasingFiltration) := by
  rw [finrank_plus_coker_eq (csdInvolution_maps_filZero M) (csdInvolution_comm_coboundary M),
    finrank_csdPlus_quot_filZero]
end ConjugateSelfDualUn
section PolarizedSymplecticOrthogonal
variable {k : Type*} [Field k]
/-- Reverse index `2g - 1 - i` on `Fin (2 * g)`. -/
@[expose] def polarRev {g : ℕ} (i : Fin (2 * g)) : Fin (2 * g) := ⟨2 * g - 1 - i.1, by omega⟩
/-- Hyperbolic sign `1` on `i < g` and `ε` on `g ≤ i` in `Fin (2 * g)`. -/
@[expose] def polarSign (g : ℕ) (ε : k) (i : Fin (2 * g)) : k := if i.1 < g then 1 else ε
theorem polarRev_polarRev {g : ℕ} (i : Fin (2 * g)) : polarRev (polarRev i) = i :=
  Fin.ext (by simp only [polarRev]; omega)
theorem polarSign_polarRev (g : ℕ) {ε : k} (hε : ε * ε = 1) (i : Fin (2 * g)) :
    polarSign g ε (polarRev i) = ε * polarSign g ε i := by
  unfold polarSign polarRev; split_ifs <;> (dsimp at *; first | omega | simp [hε])
theorem polarSign_sq (g : ℕ) {ε : k} (hε : ε * ε = 1) (i : Fin (2 * g)) :
    polarSign g ε i * polarSign g ε i = 1 := by unfold polarSign; split_ifs <;> simp [hε]
private theorem polarSign_ne_zero (g : ℕ) {ε : k} (hε : ε * ε = 1) (i : Fin (2 * g)) :
    polarSign g ε i ≠ 0 := fun hz ↦ by
  have := polarSign_sq g hε i; rw [hz, zero_mul] at this; exact zero_ne_one this
private theorem polarRev_ne {g : ℕ} {i j : Fin (2 * g)} (h : j ≠ i) : polarRev j ≠ polarRev i :=
  fun heq ↦ h (by simpa [polarRev_polarRev] using congrArg polarRev heq)
section
variable (k)
/-- Standard hyperbolic `ε`-symmetric pairing on `Fin (2 * g) → k`. -/
@[expose] def stdPolarEquiv (g : ℕ) (ε : k) (hε : ε * ε = 1) :
    (Fin (2 * g) → k) ≃ₗ[k] Module.Dual k (Fin (2 * g) → k) :=
  let toF : (Fin (2 * g) → k) →ₗ[k] Module.Dual k (Fin (2 * g) → k) := ∑ i : Fin (2 * g),
    polarSign g ε i • (LinearMap.proj (R := k) i).smulRight (LinearMap.proj (R := k) (polarRev i))
  LinearEquiv.ofBijective toF <| by
    have hinj : Function.Injective toF := (injective_iff_map_eq_zero toF).mpr fun u hu ↦ funext
      fun i ↦ by
        have h0 := LinearMap.congr_fun hu (Pi.single (M := fun _ ↦ k) (polarRev i) 1)
        simp only [toF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
          LinearMap.proj_apply, smul_eq_mul, LinearMap.zero_apply] at h0
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [Pi.single_eq_of_ne (polarRev_ne hji), mul_zero, mul_zero]) (by simp),
          Pi.single_eq_same, mul_one] at h0
        exact (mul_eq_zero.mp h0).resolve_left (polarSign_ne_zero g hε i)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj⟩
theorem stdPolarEquiv_apply (g : ℕ) (ε : k) (hε : ε * ε = 1) (u v : Fin (2 * g) → k) :
    stdPolarEquiv k g ε hε u v = ∑ i : Fin (2 * g), polarSign g ε i * u i * v (polarRev i) := by
  simp only [stdPolarEquiv, LinearEquiv.ofBijective_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul, mul_assoc]
end
variable {V : Type*} [AddCommGroup V] [Module k V]
/-- Nondegenerate `ε`-symmetric pairing (`ε² = 1`, `Φ y x = ε · Φ x y`). -/
@[expose] def IsEpsSymmetric (Φ : V ≃ₗ[k] Module.Dual k V) (ε : k) : Prop :=
  ε * ε = 1 ∧ ∀ x y : V, Φ y x = ε * Φ x y
/-- Filtration **polarization of weight `W`**: `Φ(Fil^i V) = (Fil^{W + 1 - i} V)^⊥`. -/
@[expose] def IsPolarizedFiltration (F : DecreasingFiltration k V)
    (Φ : V ≃ₗ[k] Module.Dual k V) (W : ℤ) : Prop :=
  ∀ i : ℤ, Submodule.map Φ.toLinearMap (F.fil i) = (F.fil (W + 1 - i)).dualAnnihilator
theorem IsPolarizedFiltration.mem_fil_iff {F : DecreasingFiltration k V}
    {Φ : V ≃ₗ[k] Module.Dual k V} {W : ℤ} (hpol : IsPolarizedFiltration F Φ W) (i : ℤ) (x : V) :
    x ∈ F.fil i ↔ ∀ y ∈ F.fil (W + 1 - i), Φ x y = 0 := by
  rw [← Submodule.mem_dualAnnihilator, ← hpol i]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ (Φ.injective hxy) ▸ hy⟩
/-- Frobenius compatibility of a polarization `Φ : M ≃ M^∨(W)`. -/
@[expose] def IsPolarizedPhi {p : ℕ} [CharP k p] [FiniteDimensional k V]
    (M : FilteredPhiMod k p V) (Φ : V ≃ₗ[k] Module.Dual k V) (W : ℤ)
    (hpol : IsPolarizedFiltration M.toDecreasingFiltration Φ W) : Prop :=
  ∀ (i : ℤ) (x : M.fil i), Φ (M.phi i x) = (M.twistedDual W).phi i ⟨Φ x.1, by
    change Φ x.1 ∈ (M.fil (1 - (i - W))).dualAnnihilator
    rw [show 1 - (i - W) = W + 1 - i by omega, ← hpol i]; exact ⟨x.1, x.2, rfl⟩⟩
/-- The **adjoint endomorphism** `f^* = Φ⁻¹ ∘ f^∨ ∘ Φ` with respect to `Φ : V ≃ₗ[k] V^∨`. -/
@[expose] def polarAdj (Φ : V ≃ₗ[k] Module.Dual k V) : Module.End k (Module.End k V) :=
  ⟨⟨fun f ↦ Φ.symm.toLinearMap.comp (f.dualMap.comp Φ.toLinearMap),
    fun _ _ ↦ LinearMap.ext fun x ↦ Φ.injective <| LinearMap.ext fun y ↦ by simp⟩,
    fun _ _ ↦ LinearMap.ext fun x ↦ Φ.injective <| LinearMap.ext fun y ↦ by simp⟩
/-- The **polarized Lie-algebra involution** `τ_Φ(f) = -f^*` on `End(V)`. -/
@[expose] def polarInv (Φ : V ≃ₗ[k] Module.Dual k V) : Module.End k (Module.End k V) := -polarAdj Φ
/-- The **polarized Lie algebra** `g_Φ = { f ∈ End(V) | ∀ x y, Φ(f x) y + Φ x (f y) = 0 }`. -/
abbrev polarLieAlg (Φ : V ≃ₗ[k] Module.Dual k V) : Submodule k (Module.End k V) :=
  plusSpace (polarInv Φ)
/-- The **polarized adjoint quotient** `g_Φ / Fil^0 g_Φ`. -/
abbrev polarQuot (F : DecreasingFiltration k V) (Φ : V ≃ₗ[k] Module.Dual k V) : Type _ :=
  polarLieAlg Φ ⧸ (endFil F 0).comap (polarLieAlg Φ).subtype
theorem polarAdj_pairing (Φ : V ≃ₗ[k] Module.Dual k V) (f : Module.End k V) (x y : V) :
    Φ (polarAdj Φ f x) y = Φ x (f y) := by simp [polarAdj]
theorem mem_polarLieAlg_iff (Φ : V ≃ₗ[k] Module.Dual k V) (f : Module.End k V) :
    f ∈ polarLieAlg Φ ↔ ∀ x y : V, Φ (f x) y + Φ x (f y) = 0 := by
  rw [mem_plusSpace_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ Φ.injective <| LinearMap.ext fun y ↦ ?_⟩
  · have h1 := congrArg (fun g : Module.End k V ↦ Φ (g x) y) h
    change Φ (-(polarAdj Φ f x)) y = Φ (f x) y at h1
    rw [map_neg, LinearMap.neg_apply, polarAdj_pairing] at h1; rw [← h1]; ring
  · change Φ (-(polarAdj Φ f x)) y = Φ (f x) y; rw [map_neg, LinearMap.neg_apply, polarAdj_pairing]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h x y)
theorem polarInv_involutive {Φ : V ≃ₗ[k] Module.Dual k V} {ε : k}
    (hsym : IsEpsSymmetric Φ ε) (f : Module.End k V) : polarInv Φ (polarInv Φ f) = f := by
  refine LinearMap.ext fun x ↦ Φ.injective <| LinearMap.ext fun y ↦ ?_
  have h1 : polarInv Φ (polarInv Φ f) = polarAdj Φ (polarAdj Φ f) := by
    change -polarAdj Φ (-polarAdj Φ f) = _; rw [map_neg, neg_neg]
  rw [h1, polarAdj_pairing, hsym.2 (polarAdj Φ f y) x, polarAdj_pairing, hsym.2 (f x) y,
    ← mul_assoc, hsym.1, one_mul]
theorem polarInv_maps_endFil {F : DecreasingFiltration k V} {Φ : V ≃ₗ[k] Module.Dual k V} {W : ℤ}
    (hpol : IsPolarizedFiltration F Φ W) :
    Submodule.map (polarInv Φ) (endFil F 0) ≤ endFil F 0 := by
  rintro _ ⟨f, hf, rfl⟩ i _ ⟨x, hx, hfx⟩
  rw [← hfx, add_zero, hpol.mem_fil_iff]; intro y hy; change Φ (-(polarAdj Φ f x)) y = 0
  rw [map_neg, LinearMap.neg_apply, polarAdj_pairing, neg_eq_zero]
  exact (hpol.mem_fil_iff i x).mp hx (f y) (F.mem_of_eq (add_zero _) (hf (W + 1 - i) ⟨y, hy, rfl⟩))
theorem polarInv_comm_coboundary {p : ℕ} [CharP k p] [FiniteDimensional k V]
    {M : FilteredPhiMod k p V} {Φ : V ≃ₗ[k] Module.Dual k V} {W : ℤ}
    {hpol : IsPolarizedFiltration M.toDecreasingFiltration Φ W}
    (hPhi : IsPolarizedPhi M Φ W hpol) (f : endFil M.toDecreasingFiltration 0) :
    polarInv Φ (defCoboundary M f) =
      defCoboundary M (restrictInvolution (polarInv_maps_endFil hpol) f) := by
  have hadj : polarInv Φ (adjPhi M f) =
      adjPhi M (restrictInvolution (polarInv_maps_endFil hpol) f) := by
    refine M.eq_of_comp_phi fun i x ↦ Φ.injective <| M.eq_of_comp_phi fun j y ↦ ?_
    change Φ (-(polarAdj Φ (adjPhi M f) (M.phi i x))) (M.phi j y) =
      Φ (adjPhi M (restrictInvolution (polarInv_maps_endFil hpol) f) (M.phi i x)) (M.phi j y)
    rw [map_neg, LinearMap.neg_apply, polarAdj_pairing, adjPhi_apply_phi M f j y,
      adjPhi_apply_phi M _ i x, hPhi i x, hPhi i _]
    have h1 : ∀ (α : (M.twistedDual W).fil i) (z : M.fil j),
        (M.twistedDual W).phi i α (M.phi j z) = if j = -(i - W) then α.1 z.1 else 0 :=
      fun α z ↦ M.dual_phi_pairing (i - W) j α z
    rw [h1, h1]; split_ifs
    · change -(Φ x.1 (f.1 y.1)) = Φ (-(polarAdj Φ f.1 x.1)) y.1
      rw [map_neg, LinearMap.neg_apply, polarAdj_pairing]
    · simp
  change polarInv Φ (f.1 - adjPhi M f) = polarInv Φ f.1 - adjPhi M _; rw [map_sub, hadj]
/-- **Polarized `H^1_{f, Φ}` formula**: `dim H^1_{f, Φ}(M) = dim H^0_Φ(M) + dim(g_Φ / Fil^0)`. -/
theorem finrank_H1f_polar {p : ℕ} [CharP k p] [FiniteDimensional k V]
    {M : FilteredPhiMod k p V} {Φ : V ≃ₗ[k] Module.Dual k V} {W : ℤ}
    {hpol : IsPolarizedFiltration M.toDecreasingFiltration Φ W} (hPhi : IsPolarizedPhi M Φ W hpol) :
    Module.finrank k (polarLieAlg Φ ⧸ LinearMap.range (plusCoboundary (polarInv_maps_endFil hpol)
        (polarInv_comm_coboundary hPhi))) =
      Module.finrank k (LinearMap.ker (plusCoboundary (polarInv_maps_endFil hpol)
        (polarInv_comm_coboundary hPhi))) +
        Module.finrank k (polarQuot M.toDecreasingFiltration Φ) :=
  finrank_plus_coker_eq (polarInv_maps_endFil hpol) (polarInv_comm_coboundary hPhi)
section
variable (k)
theorem stdPolarEquiv_isEpsSymmetric (g : ℕ) (ε : k) (hε : ε * ε = 1) :
    IsEpsSymmetric (stdPolarEquiv k g ε hε) ε := ⟨hε, fun u v ↦ by
  rw [stdPolarEquiv_apply, stdPolarEquiv_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ polarRev i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa [polarRev_polarRev] using congrArg polarRev h)
    (fun j _ ↦ ⟨polarRev j, Finset.mem_univ _, polarRev_polarRev j⟩) fun i _ ↦ ?_
  rw [polarRev_polarRev, polarSign_polarRev g hε i, show polarSign g ε i * v i * u (polarRev i) =
    (ε * ε) * (polarSign g ε i * u (polarRev i) * v i) by rw [hε]; ring]; ring⟩
theorem stdPolarEquiv_isPolarizedFiltration {g : ℕ} (ε : k) (hε : ε * ε = 1) (w : Fin (2 * g) → ℤ)
    (W : ℤ) (hw : ∀ i : Fin (2 * g), w (polarRev i) = W - w i) :
    IsPolarizedFiltration (coordWeightFiltration k w) (stdPolarEquiv k g ε hε) W := fun t ↦ by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; rw [Submodule.mem_dualAnnihilator]; intro v hv
    rw [LinearEquiv.coe_toLinearMap, stdPolarEquiv_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hlt : w i < t
    · rw [hu i hlt, mul_zero, zero_mul]
    · rw [hv (polarRev i) (by rw [hw i]; omega), mul_zero]
  · intro α hα; let u := (stdPolarEquiv k g ε hε).symm α
    refine ⟨u, fun i hi ↦ ?_, (stdPolarEquiv k g ε hε).apply_symm_apply α⟩
    have h0 : stdPolarEquiv k g ε hε u (Pi.single (M := fun _ ↦ k) (polarRev i) 1) = 0 := by
      rw [(stdPolarEquiv k g ε hε).apply_symm_apply]; exact (Submodule.mem_dualAnnihilator α).mp hα
        _ fun s hs ↦ Pi.single_eq_of_ne (fun h ↦ by rw [h, hw i] at hs; omega) 1
    rw [stdPolarEquiv_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [Pi.single_eq_of_ne (polarRev_ne hji), mul_zero]) (by simp),
      Pi.single_eq_same, mul_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (polarSign_ne_zero g hε i)
end
private theorem card_polar_pairs (g : ℕ) (isSymp : Bool) :
    ((Finset.univ : Finset (Fin (2 * g) × Fin (2 * g))).filter (fun p ↦ p.1 < p.2 ∧
      if isSymp then p.1.1 + p.2.1 ≤ 2 * g - 1 else p.1.1 + p.2.1 < 2 * g - 1)).card =
      if isSymp then g ^ 2 else g * (g - 1) := by
  let P : Fin (2 * g) → Fin (2 * g) → Prop := fun i j ↦
    i < j ∧ if isSymp then i.1 + j.1 ≤ 2 * g - 1 else i.1 + j.1 < 2 * g - 1
  have hrow : ∀ i : Fin (2 * g), ((Finset.univ : Finset (Fin (2 * g))).filter (P i)).card =
      if i.1 < g then 2 * (g - 1 - i.1) + (if isSymp then 1 else 0) else 0 := fun i ↦ by
    by_cases h : i.1 < g
    · simp only [h, ↓reduceIte]
      rw [Finset.card_bij (s := (Finset.univ : Finset (Fin (2 * g))).filter (P i))
        (t := Finset.Ico (i.1 + 1) (2 * g - i.1 - if isSymp then 0 else 1)) (fun j _ ↦ j.1)
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_Ico, P, Fin.lt_def] at hj ⊢
                       cases isSymp <;> simp at hj ⊢ <;> omega) (fun _ _ _ _ heq ↦ Fin.ext heq)
        (fun n hn ↦ by simp only [Finset.mem_Ico] at hn; exact ⟨⟨n, by cases isSymp <;>
          simp at hn <;> omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr
            (by dsimp; omega), by cases isSymp <;> simp at hn ⊢ <;> omega⟩, rfl⟩), Nat.card_Ico]
      cases isSymp <;> simp <;> omega
    · simp only [h, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp only [P, Fin.lt_def]; cases isSymp <;> simp <;> omega
  change ((Finset.univ : Finset (Fin (2 * g) × Fin (2 * g))).filter (fun p ↦ P p.1 p.2)).card = _
  simp_rw [Finset.card_filter, Fintype.sum_prod_type, ← Finset.card_filter, hrow]
  rw [← Finset.sum_filter, show ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * g) ↦ i.1 < g),
        (2 * (g - 1 - i.1) + (if isSymp then 1 else 0)) =
      ∑ j : Fin g, (2 * j.1 + (if isSymp then 1 else 0)) from Finset.sum_bij
      (fun i hi ↦ ⟨g - 1 - i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ hi1 _ hi2 h ↦ by
        have := (Finset.mem_filter.mp hi1).2; have := (Finset.mem_filter.mp hi2).2
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨g - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩) (fun _ _ ↦ rfl)]
  have hind : ∀ n : ℕ, ∑ j : Fin n, (2 * j.1 + (if isSymp then 1 else 0)) =
      if isSymp then n ^ 2 else n * (n - 1) := fun n ↦ by
    induction n with
    | zero => cases isSymp <;> simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      cases isSymp with | true => simp; ring | false => cases m with | zero => simp | succ _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]; ring
  exact hind g
private theorem finrank_stdPolar_quot_bool {g : ℕ} (isSymp : Bool) (h2 : (2 : k) ≠ 0)
    {w : Fin (2 * g) → ℤ} (hw : StrictMono w) :
    let ε : k := if isSymp then -1 else 1; have hε : ε * ε = 1 := by cases isSymp <;> simp [ε]
    Module.finrank k (polarQuot (coordWeightFiltration k w) (stdPolarEquiv k g ε hε)) =
      if isSymp then g ^ 2 else g * (g - 1) := by
  intro ε hε; let Φ := stdPolarEquiv k g ε hε
  let eb : Fin (2 * g) → (Fin (2 * g) → k) := fun j ↦ Pi.single (M := fun _ ↦ k) j 1
  let M : Module.End k (Fin (2 * g) → k) → Fin (2 * g) → Fin (2 * g) → k := fun f i j ↦ f (eb j) i
  have hpair_basis : ∀ (f : Module.End k (Fin (2 * g) → k)) (i j : Fin (2 * g)),
      Φ (f (eb j)) (eb (polarRev i)) = polarSign g ε i * M f i j ∧
      Φ (eb j) (f (eb (polarRev i))) = polarSign g ε j * M f (polarRev j) (polarRev i) :=
    fun f i j ↦ ⟨by
      rw [stdPolarEquiv_apply, Finset.sum_eq_single i (fun t _ hti ↦ by
        simp only [eb, Pi.single_eq_of_ne (polarRev_ne hti), mul_zero]) (by simp)]
      simp only [eb, M, Pi.single_eq_same, mul_one], by
      rw [stdPolarEquiv_apply, Finset.sum_eq_single j (fun t _ htj ↦ by
        simp only [eb, Pi.single_eq_of_ne htj, mul_zero, zero_mul]) (by simp)]
      simp only [eb, M, Pi.single_eq_same, mul_one]⟩
  have hmem_pol : ∀ f : Module.End k (Fin (2 * g) → k), f ∈ polarLieAlg Φ ↔ ∀ i j : Fin (2 * g),
      polarSign g ε i * M f i j + polarSign g ε j * M f (polarRev j) (polarRev i) = 0 := fun f ↦ by
    rw [mem_polarLieAlg_iff]; refine ⟨fun hf i j ↦ ?_, fun hf x y ↦ by
        have hx : x = ∑ j : Fin (2 * g), x j • eb j := funext fun _ ↦ by
          simp [eb, Finset.sum_apply, Pi.single_apply]
        have hy : y = ∑ i : Fin (2 * g), y (polarRev i) • eb (polarRev i) := funext fun t ↦ by
          rw [Finset.sum_apply, Finset.sum_eq_single (polarRev t) (fun i _ hi ↦ by
            simp only [eb, Pi.smul_apply, Pi.single_eq_of_ne fun (h : t = polarRev i) ↦
              hi (by rw [h, polarRev_polarRev]), smul_zero]) (by simp)]
          simp only [eb, Pi.smul_apply, polarRev_polarRev, Pi.single_eq_same, smul_eq_mul, mul_one]
        conv_lhs => rw [hx, hy]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
          rw [← mul_add, (hpair_basis f j i).1, (hpair_basis f j i).2, hf j i, mul_zero])⟩
    have h := hf (eb j) (eb (polarRev i)); rwa [(hpair_basis f i j).1, (hpair_basis f i j).2] at h
  have hmem_fil : ∀ f : Module.End k (Fin (2 * g) → k),
      f ∈ endFil (coordWeightFiltration k w) 0 ↔ ∀ i j : Fin (2 * g), i < j → M f i j = 0 := fun f ↦
    ⟨fun hf i j hij ↦ (hf (w j) ⟨_, fun s hs ↦
        Pi.single_eq_of_ne (fun h ↦ by subst h; omega) 1, rfl⟩) i (by rw [add_zero]; exact hw hij),
      fun hf t _ ⟨v, hv, hfv⟩ ↦ hfv ▸ fun i hi ↦ by
        rw [show v = ∑ j : Fin (2 * g), v j • eb j by
          funext _; simp [eb, Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i < j
        · change v j * M f i j = 0; rw [hf i j hij, mul_zero]
        · rw [hv j (lt_of_le_of_lt (hw.monotone (not_lt.mp hij)) (by omega)), zero_mul]⟩
  let S_idx : Finset (Fin (2 * g) × Fin (2 * g)) := Finset.univ.filter (fun p ↦ p.1 < p.2 ∧
    if isSymp then p.1.1 + p.2.1 ≤ 2 * g - 1 else p.1.1 + p.2.1 < 2 * g - 1)
  let proj : polarLieAlg Φ →ₗ[k] (S_idx → k) :=
    ⟨⟨fun f p ↦ M f.1 p.1.1 p.1.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hker : LinearMap.ker proj =
      (endFil (coordWeightFiltration k w) 0).comap (polarLieAlg Φ).subtype := by
    ext ⟨f, hf⟩; rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hmem_fil]
    refine ⟨fun h i j hij ↦ ?_,
      fun h ↦ funext fun ⟨⟨i, j⟩, hp⟩ ↦ h i j (Finset.mem_filter.mp hp).2.1⟩
    have hpol_ij := (hmem_pol f).mp hf i j; by_cases hlt : i.1 + j.1 < 2 * g - 1
    · exact congrFun h ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, by
        cases isSymp <;> simp [hlt, le_of_lt hlt]⟩⟩
    · by_cases heq : i.1 + j.1 = 2 * g - 1
      · cases isSymp with
        | true => exact congrFun h ⟨(i, j), by simp [S_idx, hij, heq]⟩
        | false =>
          rw [show polarRev j = i from Fin.ext (by simp only [polarRev]; omega),
            show polarRev i = j from Fin.ext (by simp only [polarRev]; omega)] at hpol_ij
          have hs : polarSign g (1 : k) i = 1 ∧ polarSign g (1 : k) j = 1 := by
            unfold polarSign; split_ifs <;> simp
          change polarSign g (1 : k) i * M f i j + polarSign g (1 : k) j * M f i j = 0 at hpol_ij
          rw [hs.1, hs.2, one_mul, ← two_mul] at hpol_ij
          exact (mul_eq_zero.mp hpol_ij).resolve_left h2
      · have hs : (polarRev j).1 + (polarRev i).1 < 2 * g - 1 := by simp only [polarRev]; omega
        have h0 : M f (polarRev j) (polarRev i) = 0 := congrFun h ⟨(polarRev j, polarRev i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp only [polarRev]; omega),
            by cases isSymp <;> simp [hs, le_of_lt hs]⟩⟩
        rw [h0, mul_zero, add_zero] at hpol_ij
        exact (mul_eq_zero.mp hpol_ij).resolve_left (polarSign_ne_zero g hε i)
  have hsurj : Function.Surjective proj := fun c ↦ by
    let entry : Matrix (Fin (2 * g)) (Fin (2 * g)) k := fun i j ↦
      if h : (i, j) ∈ S_idx then c ⟨(i, j), h⟩
      else if h' : (polarRev j, polarRev i) ∈ S_idx then
        -(polarSign g ε i * polarSign g ε j) * c ⟨(polarRev j, polarRev i), h'⟩ else 0
    let f : Module.End k (Fin (2 * g) → k) := Matrix.toLin' entry
    have hMf : ∀ i j, M f i j = entry i j := fun i j ↦ by
      simp only [M, eb, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun t _ htj ↦ by rw [Pi.single_eq_of_ne htj, mul_zero]) (by simp),
        Pi.single_eq_same, mul_one]
    have hf_pol : f ∈ polarLieAlg Φ := (hmem_pol f).mpr fun i j ↦ by
      rw [hMf, hMf]; unfold entry; by_cases h1 : (i, j) ∈ S_idx
      · by_cases h2' : (polarRev j, polarRev i) ∈ S_idx
        · have hdisj : i.1 + j.1 = 2 * g - 1 ∧ isSymp = true := by
            have h1' := (Finset.mem_filter.mp h1).2; have h2'' := (Finset.mem_filter.mp h2').2
            have := i.2; have := j.2; simp only [Fin.lt_def, polarRev] at h1' h2''
            cases isSymp with | true => simp at h1' h2''; exact ⟨by omega, rfl⟩
                              | false => simp at h1' h2''; omega
          have hri : polarRev i = j := Fin.ext (by simp only [polarRev]; omega)
          have hrj : polarRev j = i := Fin.ext (by simp only [polarRev]; omega)
          simp only [h1, h2', ↓reduceDIte]
          rw [show (⟨(polarRev j, polarRev i), h2'⟩ : S_idx) = ⟨(i, j), h1⟩ from
            Subtype.ext (Prod.ext hrj hri), show polarSign g ε j = -polarSign g ε i by
              rw [← hri, polarSign_polarRev g hε i]; simp [ε, hdisj.2]]; ring
        · simp only [h1, h2', polarRev_polarRev, ↓reduceDIte]
          rw [polarSign_polarRev g hε j, polarSign_polarRev g hε i]; have hq := polarSign_sq g hε j
          rw [show polarSign g ε i * c ⟨(i, j), h1⟩ + polarSign g ε j *
              (-(ε * polarSign g ε j * (ε * polarSign g ε i)) * c ⟨(i, j), h1⟩) =
              (1 - polarSign g ε j * polarSign g ε j * (ε * ε)) * polarSign g ε i *
                c ⟨(i, j), h1⟩ by ring, hq, hε]; ring
      · by_cases h2' : (polarRev j, polarRev i) ∈ S_idx
        · simp only [h1, h2', ↓reduceDIte]
          rw [show polarSign g ε i * (-(polarSign g ε i * polarSign g ε j) *
                c ⟨(polarRev j, polarRev i), h2'⟩) +
              polarSign g ε j * c ⟨(polarRev j, polarRev i), h2'⟩ =
              (1 - polarSign g ε i * polarSign g ε i) * polarSign g ε j *
                c ⟨(polarRev j, polarRev i), h2'⟩ by ring, polarSign_sq g hε i]; ring
        · simp [h1, h2', polarRev_polarRev]
    exact ⟨⟨f, hf_pol⟩, funext fun ⟨⟨i, j⟩, hp⟩ ↦ by simp [proj, hMf, entry, hp]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := k) (V := polarLieAlg Φ)
    (V₂ := S_idx → k) proj
  let P : Submodule k (polarLieAlg Φ) :=
    (endFil (coordWeightFiltration k w) 0).comap (polarLieAlg Φ).subtype
  have hq := Submodule.finrank_quotient_add_finrank (R := k) (M := polarLieAlg Φ) P
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrk
  have heq : Module.finrank k (polarQuot (coordWeightFiltration k w) Φ) =
      Module.finrank k (S_idx → k) := by dsimp only [polarQuot, P] at hq ⊢; omega
  change Module.finrank k (polarQuot (coordWeightFiltration k w) Φ) = _
  rw [heq, Module.finrank_pi, Fintype.card_coe]; exact card_polar_pairs g isSymp
/-- **Symplectic (`GSp(2g)` / `Sp(2g)`) regular polarized quotient dimension**: `g^2`. -/
theorem finrank_symplectic_quot_filZero {g : ℕ} (h2 : (2 : k) ≠ 0) {w : Fin (2 * g) → ℤ}
    (hw : StrictMono w) : Module.finrank k (polarQuot (coordWeightFiltration k w)
      (stdPolarEquiv k g (-1) (by ring))) = g ^ 2 := by
  simpa using finrank_stdPolar_quot_bool (k := k) (g := g) true h2 hw
/-- **Orthogonal (`SO(2g)`) regular polarized quotient dimension**: `g(g - 1)`. -/
theorem finrank_orthogonal_quot_filZero {g : ℕ} (h2 : (2 : k) ≠ 0) {w : Fin (2 * g) → ℤ}
    (hw : StrictMono w) : Module.finrank k (polarQuot (coordWeightFiltration k w)
      (stdPolarEquiv k g 1 (by ring))) = g * (g - 1) := by
  simpa using finrank_stdPolar_quot_bool (k := k) (g := g) false h2 hw
end PolarizedSymplecticOrthogonal
end PolarizedInvolutionSection
/-! ### 5. Local Euler–Poincaré Balance Comparison -/
section EulerPoincareSection
/-- **Local Euler–Poincaré balance defect**: `dim(g / Fil^0 g) - dim(g^{c = +1})`. -/
@[expose] def eulerPoincareDefect (tanDim archPlusDim : ℕ) : ℤ := (tanDim : ℤ) - (archPlusDim : ℤ)
/-- Archimedean `+1`-eigenspace dimension for odd `GL_2` / `SL_2` (`1`). -/
@[expose] def gl2OddArchPlus : ℕ := 1
/-- Archimedean `+1`-eigenspace dimension for conjugate-self-dual `U(n)` (`n(n - 1)/2`). -/
@[expose] def unArchPlus (n : ℕ) : ℕ := n * (n - 1) / 2
/-- Archimedean `+1`-eigenspace dimension for odd `GSp(2g)` (`g^2`). -/
@[expose] def gspOddArchPlus (g : ℕ) : ℕ := g ^ 2
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
theorem eulerPoincare_balance_gl2 (F : DecreasingFiltration k V)
    (hreg : F.IsRegular) (hdim : Module.finrank k V = 2) :
    eulerPoincareDefect (Module.finrank k (adQuot F)) gl2OddArchPlus = 0 := by
  simp [eulerPoincareDefect, finrank_end_quot_filZero_of_regular F hreg, hdim, gl2OddArchPlus]
theorem eulerPoincare_balance_un {p : ℕ} [CharP k p] (M : FilteredPhiMod k p V)
    (hreg : M.IsRegular) : eulerPoincareDefect (Module.finrank k (csdPlusQuot M))
      (unArchPlus (Module.finrank k V)) = 0 := by
  rw [eulerPoincareDefect, finrank_csdPlus_quot_filZero,
    finrank_end_quot_filZero_of_regular M.toDecreasingFiltration hreg, unArchPlus, sub_self]
theorem eulerPoincare_balance_gsp {g : ℕ} (h2 : (2 : k) ≠ 0) {w : Fin (2 * g) → ℤ}
    (hw : StrictMono w) :
    eulerPoincareDefect (Module.finrank k (polarQuot (coordWeightFiltration k w)
      (stdPolarEquiv k g (-1) (by ring)))) (gspOddArchPlus g) = 0 := by
  rw [eulerPoincareDefect, finrank_symplectic_quot_filZero h2 hw, gspOddArchPlus, sub_self]
theorem eulerPoincare_imbalance_of_single_weight (F : DecreasingFiltration k V) {w : ℤ}
    (hw : F.hodgeMult w = Module.finrank k V) (h2 : 2 ≤ Module.finrank k V) :
    eulerPoincareDefect (Module.finrank k (adQuot F)) (unArchPlus (Module.finrank k V)) < 0 := by
  rw [eulerPoincareDefect, finrank_end_quot_filZero_of_single_weight F hw, unArchPlus]
  have := Nat.mul_le_mul h2 (by omega : 1 ≤ Module.finrank k V - 1); omega
end EulerPoincareSection
/-! ### 6. Closed `0`-Binder Concrete Realizations (`p = 5, 7`) and Sharp Counterexamples -/
section TangentRealizationsSection
private theorem coord_inFL {k : Type*} [Field k] {p d : ℕ} {w : Fin d → ℤ} (hp : 2 ≤ p)
    (hw : ∀ j : Fin d, 0 ≤ w j ∧ w j ≤ (p : ℤ) - 2) :
    (coordWeightFiltration k w).InFontaineLaffailleRange p :=
  ((coordWeightFiltration k w).inFontaineLaffailleRange_iff_hasWeightBounds hp).mpr
    (coordWeightFiltration_hasWeightBounds k w (by omega) hw)
private theorem finrank_adQuot_coord_inj {k : Type*} [Field k] {n : ℕ} {w : Fin n → ℤ}
    (hinj : Function.Injective w) :
    Module.finrank k (adQuot (coordWeightFiltration k w)) = n * (n - 1) / 2 := by
  rw [finrank_end_quot_filZero_of_regular _ (coordWeightFiltration_isRegular_of_injective k hinj),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
private theorem finrank_adQuot_zero_one {k : Type*} [Field k] {n : ℕ} {w : Fin n → ℤ}
    (hw : ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ 1) :
    2 * Module.finrank k (adQuot (coordWeightFiltration k w)) +
      (coordWeightFiltration k w).hodgeMult 0 ^ 2 +
      (coordWeightFiltration k w).hodgeMult 1 ^ 2 = n ^ 2 := by
  have h := two_mul_finrank_end_quot_add_sum_sq (coordWeightFiltration k w)
    (coordWeightFiltration_hasWeightBounds (a := 0) (b := 1) k w (by omega) hw)
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
private theorem not_inFL_of_coord_top {k : Type*} [Field k] {p : ℕ} {w : Fin 2 → ℤ}
    (h1 : w 1 = (p : ℤ) - 1) : ¬ (coordWeightFiltration k w).InFontaineLaffailleRange p :=
  fun hr ↦ by
    have hm : (![(0 : k), 1] : Fin 2 → k) ∈ (coordWeightFiltration k w).fil ((p : ℤ) - 1) :=
      fun j hj ↦ by fin_cases j <;> simp [h1] at hj ⊢
    rw [hr.2.2, Submodule.mem_bot] at hm; exact one_ne_zero (congrFun hm 1)
/-- **Concrete Realization 1 (`GL_2`, `n = 2`, regular weights `(0, 1)` at `p = 5, 7`)**. -/
theorem gl2_regular_p5_p7_realization :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0, 1] !![1, 0; 0, 2] (by decide +revert)
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![0, 1] !![0, -1; 1, 0] (by decide +revert)
    M5.InFontaineLaffailleRange 5 ∧ M7.InFontaineLaffailleRange 7 ∧
      Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration) = 1 ∧
      Module.finrank (ZMod 5) (adZeroQuot M5.toDecreasingFiltration) = 1 ∧
      Module.finrank (ZMod 5) (H1f M5) =
        Module.finrank (ZMod 5) (FilteredPhiHom.submodule M5 M5) + 1 ∧
      Module.finrank (ZMod 5) (H1fZero M5) = Module.finrank (ZMod 5) (H0Zero M5) + 1 ∧
      eulerPoincareDefect (Module.finrank (ZMod 7) (adQuot M7.toDecreasingFiltration))
        gl2OddArchPlus = 0 := by
  intro _ _ M5 M7; have hd5 : Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration) = 1 :=
    finrank_adQuot_coord_inj (k := ZMod 5) (by decide)
  exact ⟨coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    hd5, by rw [finrank_slEnd_quot_filZero, hd5], by rw [finrank_H1f, hd5],
    by rw [finrank_H1fZero, hd5], eulerPoincare_balance_gl2 M7.toDecreasingFiltration
      (coordWeightFiltration_isRegular_of_injective (ZMod 7) (by decide)) (by simp)⟩
/-- **Concrete Realization 2 (`U(3)`, `n = 3`, regular weights `(0, 1, 2)` at `p = 5, 7`)**. -/
theorem u3_regular_p5_p7_realization :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0, 1, 2]
      !![(0 : ZMod 5), 0, 1; 1, 0, 0; 0, 1, 0] (by decide +revert)
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![0, 1, 2]
      !![(1 : ZMod 7), 0, 0; 0, 2, 0; 0, 0, 3] (by decide +revert)
    M5.InFontaineLaffailleRange 5 ∧ M7.InFontaineLaffailleRange 7 ∧
      Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration) = 3 ∧
      Module.finrank (ZMod 7) (adQuot M7.toDecreasingFiltration) = 3 ∧
      Module.finrank (ZMod 5) (csdAmbientQuot M5) = 6 ∧
      Module.finrank (ZMod 5) (csdPlusQuot M5) = 3 ∧
      eulerPoincareDefect (Module.finrank (ZMod 5) (csdPlusQuot M5)) (unArchPlus 3) = 0 := by
  intro _ _ M5 M7; have hd5 : Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration) = 3 :=
    finrank_adQuot_coord_inj (k := ZMod 5) (by decide)
  have hreg5 : M5.IsRegular := coordWeightFiltration_isRegular_of_injective (ZMod 5) (by decide)
  exact ⟨coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    hd5, finrank_adQuot_coord_inj (k := ZMod 7) (by decide),
    by rw [finrank_csdAmbient_quot_filZero, hd5], by rw [finrank_csdPlus_quot_filZero, hd5],
    by simpa using eulerPoincare_balance_un M5 hreg5⟩
private theorem strictMono_0123 : StrictMono (![0, 1, 2, 3] : Fin 4 → ℤ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
/-- **Concrete Realization 3 (`GL_4` dim `6` and symplectic `GSp_4` dim `4` at `p = 5, 7`)**. -/
theorem gl4_gsp4_regular_p5_p7_realization :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let F5 := coordWeightFiltration (ZMod 5) ![0, 1, 2, 3]
    let F7 := coordWeightFiltration (ZMod 7) ![0, 1, 2, 3]
    let Φ5 := stdPolarEquiv (ZMod 5) 2 (-1) (by ring)
    let Φ7 := stdPolarEquiv (ZMod 7) 2 (-1) (by ring)
    F5.InFontaineLaffailleRange 5 ∧ F7.InFontaineLaffailleRange 7 ∧
      Module.finrank (ZMod 5) (adQuot F5) = 6 ∧ Module.finrank (ZMod 7) (adQuot F7) = 6 ∧
      Module.finrank (ZMod 5) (polarQuot F5 Φ5) = 4 ∧
      Module.finrank (ZMod 7) (polarQuot F7 Φ7) = 4 ∧
      eulerPoincareDefect (Module.finrank (ZMod 7) (polarQuot F7 Φ7)) (gspOddArchPlus 2) = 0 := by
  intro _ _ F5 F7 Φ5 Φ7; have hs := strictMono_0123
  exact ⟨coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    finrank_adQuot_coord_inj (k := ZMod 5) (by decide),
    finrank_adQuot_coord_inj (k := ZMod 7) (by decide),
    by simpa [F5, Φ5] using finrank_symplectic_quot_filZero (k := ZMod 5) (g := 2) (by decide) hs,
    by simpa [F7, Φ7] using finrank_symplectic_quot_filZero (k := ZMod 7) (g := 2) (by decide) hs,
    by simpa [F7, Φ7] using eulerPoincare_balance_gsp (k := ZMod 7) (g := 2) (by decide) hs⟩
/-- **Concrete Realization 4 (Repeated-weight non-regular cases at `p = 5, 7`)**. -/
theorem repeated_weight_nonregular_p5_p7_realization :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let F5 := coordWeightFiltration (ZMod 5) ![0, 0, 1]
    let F7 := coordWeightFiltration (ZMod 7) ![0, 0, 1, 1]
    F5.InFontaineLaffailleRange 5 ∧ F7.InFontaineLaffailleRange 7 ∧
      ¬ F5.IsRegular ∧ ¬ F7.IsRegular ∧
      Module.finrank (ZMod 5) (adQuot F5) = 2 ∧ Module.finrank (ZMod 7) (adQuot F7) = 4 := by
  intro _ _ F5 F7; have hm50 : F5.hodgeMult 0 = 2 := by rw [coordWeightFiltration_hodgeMult]; decide
  have hm51 : F5.hodgeMult 1 = 1 := by rw [coordWeightFiltration_hodgeMult]; decide
  have hm70 : F7.hodgeMult 0 = 2 := by rw [coordWeightFiltration_hodgeMult]; decide
  have hm71 : F7.hodgeMult 1 = 2 := by rw [coordWeightFiltration_hodgeMult]; decide
  have h5q := finrank_adQuot_zero_one (k := ZMod 5) (w := ![0, 0, 1]) fun j ↦ by
    fin_cases j <;> decide
  have h7q := finrank_adQuot_zero_one (k := ZMod 7) (w := ![0, 0, 1, 1]) fun j ↦ by
    fin_cases j <;> decide
  dsimp only [F5, F7] at hm50 hm51 hm70 hm71 ⊢
  exact ⟨coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide,
    coord_inFL (by omega) fun j ↦ by fin_cases j <;> decide, fun hr ↦ by have := hr 0; omega,
    fun hr ↦ by have := hr 0; omega, by norm_num [hm50, hm51] at h5q; omega,
    by norm_num [hm70, hm71] at h7q; omega⟩
/-- **Sharp Counterexample 1 (Equal-weight collapse to `dim(End/Fil^0) = 0`)** at `p = 5, 7`. -/
theorem equal_weights_collapse_counterexample :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M5 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![1, 1, 1]
      !![(1 : ZMod 5), 0, 0; 0, 2, 0; 0, 0, 3] (by decide +revert)
    let M7 := mkMatrixFilteredPhiMod (ZMod 7) 7 ![2, 2] !![1, 0; 0, 2] (by decide +revert)
    Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration) = 0 ∧
      Module.finrank (ZMod 5) (H1f M5) = Module.finrank (ZMod 5) (FilteredPhiHom.submodule M5 M5) ∧
      Module.finrank (ZMod 7) (adQuot M7.toDecreasingFiltration) = 0 ∧
      eulerPoincareDefect (Module.finrank (ZMod 5) (adQuot M5.toDecreasingFiltration))
        (unArchPlus 3) < 0 := by
  intro _ _ M5 M7; have hw5 : M5.hodgeMult 1 = Module.finrank (ZMod 5) (Fin 3 → ZMod 5) := by
    rw [show M5.hodgeMult 1 = _ from coordWeightFiltration_hodgeMult (ZMod 5) ![1, 1, 1] 1]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; decide
  have hw7 : M7.hodgeMult 2 = Module.finrank (ZMod 7) (Fin 2 → ZMod 7) := by
    rw [show M7.hodgeMult 2 = _ from coordWeightFiltration_hodgeMult (ZMod 7) ![2, 2] 2]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; decide
  have hd5 := finrank_end_quot_filZero_of_single_weight M5.toDecreasingFiltration hw5
  exact ⟨hd5, by rw [finrank_H1f, hd5, add_zero],
    finrank_end_quot_filZero_of_single_weight M7.toDecreasingFiltration hw7, by
    simpa using eulerPoincare_imbalance_of_single_weight M5.toDecreasingFiltration hw5 (by simp)⟩
/-- **Sharp Counterexample 2 (Weight gap `≥ p - 1` breaking Fontaine–Laffaille range)**. -/
theorem weight_gap_pMinusOne_counterexample :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let F5 := coordWeightFiltration (ZMod 5) ![0, 4]
    let F7 := coordWeightFiltration (ZMod 7) ![0, 6]
    ¬ F5.InFontaineLaffailleRange 5 ∧ ¬ F7.InFontaineLaffailleRange 7 ∧
      F5.IsRegular ∧ F7.IsRegular ∧
      Module.finrank (ZMod 5) (adQuot F5) = 1 ∧ Module.finrank (ZMod 7) (adQuot F7) = 1 := by
  intro _ _ _ _; exact ⟨not_inFL_of_coord_top (by norm_num), not_inFL_of_coord_top (by norm_num),
    coordWeightFiltration_isRegular_of_injective (ZMod 5) (by decide),
    coordWeightFiltration_isRegular_of_injective (ZMod 7) (by decide),
    finrank_adQuot_coord_inj (k := ZMod 5) (by decide),
    finrank_adQuot_coord_inj (k := ZMod 7) (by decide)⟩
/-- **Sharp Counterexample 3 (Polarized jumps)**: `U(3)` `3<6`, `SO(4)` `2 < GSp(4) 4 < GL_4 6`. -/
theorem nonpolarized_vs_polarized_dim_jump_counterexample :
    have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let M3 := mkMatrixFilteredPhiMod (ZMod 5) 5 ![0, 1, 2]
      !![(1 : ZMod 5), 0, 0; 0, 2, 0; 0, 0, 3] (by decide +revert)
    let F4 := coordWeightFiltration (ZMod 7) ![0, 1, 2, 3]
    let ΦSp := stdPolarEquiv (ZMod 7) 2 (-1) (by ring)
    let ΦSO := stdPolarEquiv (ZMod 7) 2 1 (by ring)
    Module.finrank (ZMod 5) (csdPlusQuot M3) < Module.finrank (ZMod 5) (csdAmbientQuot M3) ∧
      Module.finrank (ZMod 7) (polarQuot F4 ΦSO) = 2 ∧
      Module.finrank (ZMod 7) (polarQuot F4 ΦSO) < Module.finrank (ZMod 7) (polarQuot F4 ΦSp) ∧
      Module.finrank (ZMod 7) (polarQuot F4 ΦSp) < Module.finrank (ZMod 7) (adQuot F4) := by
  intro _ _ M3 F4 ΦSp ΦSO
  have hd3 : Module.finrank (ZMod 5) (adQuot M3.toDecreasingFiltration) = 3 :=
    finrank_adQuot_coord_inj (k := ZMod 5) (by decide)
  dsimp only [F4, ΦSp, ΦSO]
  rw [finrank_csdPlus_quot_filZero, finrank_csdAmbient_quot_filZero, hd3,
    finrank_adQuot_coord_inj (k := ZMod 7) (by decide),
    finrank_symplectic_quot_filZero (k := ZMod 7) (g := 2) (by decide) strictMono_0123,
    finrank_orthogonal_quot_filZero (k := ZMod 7) (g := 2) (by decide) strictMono_0123]; omega
end TangentRealizationsSection
end PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
