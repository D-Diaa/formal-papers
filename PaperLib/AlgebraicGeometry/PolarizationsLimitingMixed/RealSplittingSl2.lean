module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.RealSplittingIsometry
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2

/-!
# Real `𝔰𝔩₂`-Triples, Parity Involutions, and the Nodal Curve Witness

Building on the Cattani–Kaplan–Schmid real splitting operator `cksDelta` and the `ℝ`-split mixed
Hodge structure `cksRealSplitting` under standard Lean axioms, this module constructs the real
`𝔰𝔩₂`-grading `cksGradingY` (`Y₁`) and real Lefschetz raising operator `cksRaisingN` (`N₁⁺`)
forming an `𝔰𝔩₂`-triple `(Y₁, N₁⁺, N_ℂ)` whenever `N ≠ 0`, and analyzes the Deligne and CKS parity
involutions (`deligneParitySign` and `cksParitySign`) together with an explicit non-`ℝ`-split
counterexample on `nodalCurvePolarizedLimitingMHS Complex.I`.

## Main declarations

* `TauCeti.Hodge.MixedHodgeStructure.deligneGradingY`,
  `TauCeti.Hodge.MixedHodgeStructure.cksGradingY`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.cksRaisingN`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isSl2Triple_cksGradingY_cksRaisingN`:
  the `𝔰𝔩₂`-gradings `Y₀, Y₁`, the real `(1, 1)` Lefschetz raising operator `N₁⁺`, and the
  `𝔰𝔩₂`-triple `(Y₁, N₁⁺, N_ℂ)` when `N ≠ 0`.
* `TauCeti.Hodge.MixedHodgeStructure.deligneParitySign`,
  `TauCeti.Hodge.MixedHodgeStructure.cksParitySign`,
  `TauCeti.Hodge.MixedHodgeStructure.latticeConj_cksParitySign_of_mem`:
  Deligne and CKS parity involutions and even/odd weight conjugation parity.
* `TauCeti.Hodge.cksDelta_nodalCurveMHS_I_ne_zero`,
  `TauCeti.Hodge.isSl2Triple_nodalCurve_I`,
  `TauCeti.Hodge.ratBilinFormToComplex_deligneParitySign_ne_cksParitySign_nodalCurve_I`,
  `TauCeti.Hodge.exists_bilinForm_deligneParitySign_ne_cksParitySign_nodalCurve_I`:
  non-`ℝ`-split degenerating nodal curve witness at `τ = Complex.I`.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti.Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

section CksRealSl2

/-- Canonical `ℚ`-algebra structure on `Module.End ℂ W` induced by `algebraMap ℚ ℂ`. -/
noncomputable local instance instAlgebraRatEndComplexSl2 {W : Type*} [AddCommGroup W]
    [Module ℂ W] : Algebra ℚ (Module.End ℂ W) :=
  Algebra.compHom (Module.End ℂ W) (algebraMap ℚ ℂ)

universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-! ### 1. Real `𝔰𝔩₂`-grading `Y₁`, Lefschetz raising operator `N₁⁺`, and `IsSl2Triple` -/

namespace MixedHodgeStructure

/-- **Deligne grading operator** `Y₀(w₀) : Module.End ℂ Vℂ` acting by `(p + q - w₀ : ℤ) • id` on
`mhs.deligneSplitting p q`. -/
noncomputable def deligneGradingY (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) : Module.End ℂ Vℂ :=
  (DirectSum.toModule ℂ (ℤ × ℤ) Vℂ fun pq ↦
    (pq.1 + pq.2 - w₀ : ℤ) • (mhs.deligneSplittingFamily pq).subtype) ∘ₗ
    mhs.deligneEquiv.symm.toLinearMap

/-- `mhs.deligneGradingY w₀` acts as `(p + q - w₀ : ℤ) • x` on `x ∈ mhs.deligneSplitting p q`. -/
theorem deligneGradingY_of_mem (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.deligneGradingY w₀ x = (p + q - w₀ : ℤ) • x := by
  have hx' : x ∈ mhs.deligneSplittingFamily (p, q) := by simpa using hx
  rw [deligneGradingY, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mhs.deligneEquiv_symm_of_mem hx', ← DirectSum.lof_eq_of (R := ℂ), DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- **Cattani–Kaplan–Schmid real grading operator** `Y₁(w₀) : Module.End ℂ Vℂ` acting by
`(p + q - w₀ : ℤ) • id` on `mhs.realSplitting p q`. -/
noncomputable def cksGradingY (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) : Module.End ℂ Vℂ :=
  mhs.cksRealSplitting.deligneGradingY w₀

/-- Definitional relation `mhs.cksGradingY w₀ = mhs.cksRealSplitting.deligneGradingY w₀`. -/
theorem cksGradingY_def (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) :
    mhs.cksGradingY w₀ = mhs.cksRealSplitting.deligneGradingY w₀ := by
  rw [cksGradingY]

/-- `mhs.cksGradingY w₀` acts as `(p + q - w₀ : ℤ) • x` on `x ∈ mhs.realSplitting p q`. -/
theorem cksGradingY_of_mem (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.realSplitting p q) :
    mhs.cksGradingY w₀ x = (p + q - w₀ : ℤ) • x := by
  rw [cksGradingY_def]
  exact mhs.cksRealSplitting.deligneGradingY_of_mem w₀
    (by rwa [mhs.cksRealSplitting_deligneSplitting])

/-- `mhs.cksGradingY w₀` equals `mhs.realSplittingMod.conj (mhs.deligneGradingY w₀)`. -/
theorem cksGradingY_eq_conj (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) :
    mhs.cksGradingY w₀ = mhs.realSplittingMod.conj (mhs.deligneGradingY w₀) := by
  refine mhs.cksRealSplitting.ext_of_deligneSplitting fun p q x hx ↦ ?_
  rw [mhs.cksRealSplitting_deligneSplitting] at hx
  simp only [mhs.cksGradingY_of_mem w₀ hx, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, mhs.deligneGradingY_of_mem w₀ ((mhs.mem_realSplitting_iff p q x).1 hx),
    map_zsmul, mhs.realSplittingMod.apply_symm_apply]

/-- `mhs.cksGradingY w₀` commutes with `latticeConj hℂ` (`cksGradingY` is real). -/
theorem cksGradingY_latticeConj (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ) (x : Vℂ) :
    mhs.cksGradingY w₀ (latticeConj hℂ x) = latticeConj hℂ (mhs.cksGradingY w₀ x) := by
  have heq : (mhs.cksGradingY w₀).comp (latticeConj hℂ) =
      (latticeConj hℂ).comp (mhs.cksGradingY w₀) := by
    refine mhs.cksRealSplitting.ext_of_deligneSplitting fun p q y hy ↦ ?_
    rw [mhs.cksRealSplitting_deligneSplitting] at hy
    have hyc : latticeConj hℂ y ∈ mhs.realSplitting q p := by
      rw [← mhs.map_latticeConj_realSplitting p q]; exact ⟨y, hy, rfl⟩
    simp only [LinearMap.comp_apply, mhs.cksGradingY_of_mem w₀ hy, mhs.cksGradingY_of_mem w₀ hyc,
      map_zsmul, add_comm q p]
  exact LinearMap.congr_fun heq x

/-- Every twisted `(-1, -1)` rational endomorphism `N` satisfies
`⁅mhs.deligneGradingY w₀, N_ℂ⁆ = (-2 : ℂ) • N_ℂ`. -/
theorem lie_deligneGradingY_twistedEnd (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    ⁅mhs.deligneGradingY w₀, rationalMapToComplex hℚ hℂ hℚ hℂ N⁆ =
      (-2 : ℂ) • rationalMapToComplex hℚ hℂ hℚ hℂ N := by
  set Nℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
  have hNx : Nℂ x ∈ mhs.deligneSplitting (p - 1) (q - 1) :=
    mhs.map_deligneSplitting_twistedEnd_le N hW hF p q ⟨x, hx, rfl⟩
  change mhs.deligneGradingY w₀ (Nℂ x) - Nℂ (mhs.deligneGradingY w₀ x) = (-2 : ℂ) • Nℂ x
  rw [mhs.deligneGradingY_of_mem w₀ hNx, mhs.deligneGradingY_of_mem w₀ hx, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, ← sub_smul]
  congr 1
  push_cast
  ring

/-- Every twisted `(-1, -1)` rational endomorphism `N` satisfies
`⁅mhs.cksGradingY w₀, N_ℂ⁆ = (-2 : ℂ) • N_ℂ`. -/
theorem lie_cksGradingY_twistedEnd (mhs : MixedHodgeStructure hℚ hℂ) (w₀ : ℤ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    ⁅mhs.cksGradingY w₀, rationalMapToComplex hℚ hℂ hℚ hℂ N⁆ =
      (-2 : ℂ) • rationalMapToComplex hℚ hℂ hℚ hℂ N := by
  rw [cksGradingY_def]
  refine mhs.cksRealSplitting.lie_deligneGradingY_twistedEnd w₀ N hW fun p ↦ ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [LinearEquiv.coe_coe, mhs.twistedEnd_commutes_realSplittingMod N hW hF x]
  exact ⟨_, hF p ⟨x, hx, rfl⟩, rfl⟩

/-! #### Real weight slices and primitive slices -/

private noncomputable def realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    Submodule ℂ Vℂ :=
  ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = k), mhs.realSplitting pq.1 pq.2

private noncomputable def realPrimSlice (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (w₀ : ℤ) (r : ℕ) : Submodule ℂ Vℂ :=
  mhs.realWeightSlice (w₀ + r) ⊓ LinearMap.ker ((rationalMapToComplex hℚ hℂ hℚ hℂ N) ^ (r + 1))

private noncomputable def realStringSummand (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (w₀ : ℤ) (ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}) : Submodule ℂ Vℂ :=
  (mhs.realPrimSlice N w₀ ij.1.1).map
    ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ ij.1.2)

private lemma realSplitting_le_realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) {p q k : ℤ}
    (hk : p + q = k) : mhs.realSplitting p q ≤ mhs.realWeightSlice k :=
  le_iSup₂_of_le (p, q) hk le_rfl

private lemma realWeightSlice_le_WC (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.realWeightSlice k ≤ mhs.WC k :=
  iSup₂_le fun pq hpq ↦ hpq ▸ mhs.realSplitting_le_WC pq.1 pq.2

private lemma disjoint_realWeightSlice_WC_sub_one (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    Disjoint (mhs.realWeightSlice k) (mhs.WC (k - 1)) := by
  rw [realWeightSlice, mhs.WC_eq_iSup_realSplitting (k - 1), disjoint_iff]
  have h := iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and (A := mhs.realSplittingFamily)
    mhs.iSupIndep_realSplittingFamily (fun pq ↦ pq.1 + pq.2 = k) (fun pq ↦ pq.1 + pq.2 ≤ k - 1)
  simp only [realSplittingFamily_apply] at h
  rw [h, iSup_eq_bot]
  intro pq; rw [iSup_eq_bot]; rintro ⟨h1, h2⟩; omega

private lemma WC_sub_one_sup_realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.WC (k - 1) ⊔ mhs.realWeightSlice k = mhs.WC k := by
  refine le_antisymm (sup_le (mhs.WC_monotone (by omega)) (mhs.realWeightSlice_le_WC k)) ?_
  rw [mhs.WC_eq_iSup_realSplitting k]
  refine iSup₂_le fun pq hpq ↦ ?_
  rcases lt_or_eq_of_le hpq with hlt | heq
  · rw [mhs.WC_eq_iSup_realSplitting (k - 1)]
    exact le_sup_of_le_left (le_iSup₂_of_le pq (by omega) le_rfl)
  · exact le_sup_of_le_right (mhs.realSplitting_le_realWeightSlice heq)

private lemma isInternal_realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) :
    DirectSum.IsInternal mhs.realWeightSlice := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro k
    have hle : (⨆ (l : ℤ) (_ : l ≠ k), mhs.realWeightSlice l) ≤
        ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 ≠ k), mhs.realSplitting pq.1 pq.2 :=
      iSup₂_le fun l hlk ↦ iSup₂_le fun pq hpq ↦
        le_iSup₂_of_le pq (by omega) le_rfl
    refine Disjoint.mono_right hle ?_
    rw [realWeightSlice, disjoint_iff]
    have h := iSupIndep.iSup₂_inf_iSup₂_eq_iSup₂_and (A := mhs.realSplittingFamily)
      mhs.iSupIndep_realSplittingFamily (fun pq ↦ pq.1 + pq.2 = k) (fun pq ↦ pq.1 + pq.2 ≠ k)
    simp only [realSplittingFamily_apply] at h
    rw [h, iSup_eq_bot]
    intro pq; rw [iSup_eq_bot]; rintro ⟨h1, h2⟩; exact absurd h1 h2
  · refine top_unique ?_
    rw [← mhs.iSup_realSplittingFamily_eq_top]
    refine iSup_le fun pq ↦ ?_
    rw [realSplittingFamily_apply]
    exact le_iSup_of_le (pq.1 + pq.2) (mhs.realSplitting_le_realWeightSlice rfl)

private lemma map_latticeConj_realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    (mhs.realWeightSlice k).map (latticeConj hℂ) = mhs.realWeightSlice k := by
  rw [realWeightSlice, Submodule.map_iSup]
  refine le_antisymm (iSup_le fun pq ↦ ?_) (iSup₂_le fun pq hpq ↦ ?_)
  · rw [Submodule.map_iSup]
    refine iSup_le fun hpq ↦ ?_
    rw [mhs.map_latticeConj_realSplitting]
    exact mhs.realSplitting_le_realWeightSlice (by omega)
  · refine le_iSup_of_le pq.swap ?_
    rw [Submodule.map_iSup]
    refine le_iSup_of_le (by rw [Prod.fst_swap, Prod.snd_swap]; omega) ?_
    rw [Prod.fst_swap, Prod.snd_swap, mhs.map_latticeConj_realSplitting]

private noncomputable def realWeightSliceEquivGraded (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.realWeightSlice k ≃ₗ[ℂ] LinearMap.filtrationGraded mhs.WC k :=
  LinearEquiv.ofBijective
    (((mhs.WC (k - 1)).submoduleOf (mhs.WC k)).mkQ ∘ₗ
      Submodule.inclusion (mhs.realWeightSlice_le_WC k))
    ⟨fun x y hxy ↦ by
      have hsub : ((x - y : mhs.realWeightSlice k) : Vℂ) ∈ mhs.WC (k - 1) := by
        have h0 : ((mhs.WC (k - 1)).submoduleOf (mhs.WC k)).mkQ
            (Submodule.inclusion (mhs.realWeightSlice_le_WC k) (x - y)) = 0 := by
          rw [map_sub, map_sub, sub_eq_zero]; exact hxy
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      have hbot := (mhs.disjoint_realWeightSlice_WC_sub_one k).le_bot ⟨(x - y).2, hsub⟩
      exact sub_eq_zero.1 (Subtype.ext ((Submodule.mem_bot ℂ).1 hbot)),
    fun q ↦ by
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← mhs.WC_sub_one_sup_realWeightSlice k] at hy
      obtain ⟨u₀, hu₀, e₀, he₀, rfl⟩ := Submodule.mem_sup.1 hy
      refine ⟨⟨e₀, he₀⟩, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change e₀ - (u₀ + e₀) ∈ mhs.WC (k - 1)
      simpa only [sub_add_cancel_right] using neg_mem hu₀⟩

private lemma realWeightSliceEquivGraded_apply (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ)
    (x : mhs.realWeightSlice k) :
    mhs.realWeightSliceEquivGraded k x =
      Submodule.Quotient.mk ⟨x.1, mhs.realWeightSlice_le_WC k x.2⟩ := rfl

private lemma cksGradingY_of_mem_realWeightSlice (mhs : MixedHodgeStructure hℚ hℂ) (w₀ k : ℤ)
    {x : Vℂ} (hx : x ∈ mhs.realWeightSlice k) :
    mhs.cksGradingY w₀ x = (k - w₀ : ℤ) • x := by
  have hle : mhs.realWeightSlice k ≤
      LinearMap.ker (mhs.cksGradingY w₀ - (k - w₀ : ℤ) • LinearMap.id) := by
    refine iSup₂_le fun pq hpq y hy ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mhs.cksGradingY_of_mem w₀ hy, hpq,
      LinearMap.smul_apply, LinearMap.id_apply, sub_self]
  exact sub_eq_zero.1 (hle hx)

end MixedHodgeStructure

namespace IsPolarizedLimitingMHS

variable {w₀ : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

/-- `mhs.deligneGradingY w₀` is an infinitesimal isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem isInfinitesimalIsometry_deligneGradingY
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry (mhs.deligneGradingY w₀) := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
  have hbilin : Qℂ.compl₁₂ (mhs.deligneGradingY w₀) LinearMap.id +
      Qℂ.compl₁₂ LinearMap.id (mhs.deligneGradingY w₀) = 0 := by
    refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
    refine mhs.ext_of_deligneSplitting fun r s y hy ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, mhs.deligneGradingY_of_mem w₀ hx, mhs.deligneGradingY_of_mem w₀ hy,
      map_zsmul, LinearMap.smul_apply, ← add_zsmul]
    by_cases hrs : (r, s) = (w₀ - p, w₀ - q)
    · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
      have hzero : (p + q - w₀) + (w₀ - p + (w₀ - q) - w₀) = 0 := by omega
      rw [hzero, zero_smul]
    · rw [hL.deligneSplitting_orthogonal_of_ne p q r s hrs hx hy, smul_zero]
  intro x y
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.compl₁₂_apply,
    LinearMap.id_apply] using LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y

/-- `mhs.cksGradingY w₀` is an infinitesimal isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem isInfinitesimalIsometry_cksGradingY
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry (mhs.cksGradingY w₀) := by
  rw [MixedHodgeStructure.cksGradingY_def]
  exact hL.cksRealSplitting.isInfinitesimalIsometry_deligneGradingY

/-- On `hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N`,
`⁅mhs.cksGradingY w₀, N_ℂ⁆ = (-2 : ℂ) • N_ℂ`. -/
theorem lie_cksGradingY_monodromy (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    ⁅mhs.cksGradingY w₀, rationalMapToComplex hℚ hℂ hℚ hℂ N⁆ =
      (-2 : ℂ) • rationalMapToComplex hℚ hℂ hℚ hℂ N :=
  mhs.lie_cksGradingY_twistedEnd w₀ N
    (hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀) hL.map_F_le

private lemma isMonodromyWeightFiltration_WC
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    LinearMap.IsMonodromyWeightFiltration
      (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) w₀ mhs.WC := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  have hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
    hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀
  have hnil : IsNilpotent Nℂ := mhs.isNilpotent_of_mem_pearlsteinMinusSubspace
    (mhs.rationalMapToComplex_mem_pearlsteinMinusSubspace N hW hL.map_F_le)
  have hWC : mhs.WC = Nℂ.monodromyWeightFiltration w₀ := by
    funext k
    rw [MixedHodgeStructure.WC_def, hL.WQ_eq,
      rationalToComplexSubmodule_endMonodromyWeightFiltration]
  exact hWC ▸ Nℂ.isMonodromyWeightFiltration_monodromyWeightFiltration hnil w₀

private lemma map_realSplitting_monodromy_pow_le
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (j : ℕ) (p q : ℤ) :
    (mhs.realSplitting p q).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ j) ≤
      mhs.realSplitting (p - (j : ℤ)) (q - (j : ℤ)) := by
  have hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
    hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀
  induction j generalizing p q with
  | zero =>
    rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
    simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono (ih p q)).trans
      ((mhs.map_realSplitting_twistedEnd_le N hW hL.map_F_le _ _).trans ?_)
    exact le_of_eq (by congr 1 <;> omega)

private lemma map_realWeightSlice_monodromy_pow_le
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (j : ℕ) (k : ℤ) :
    (mhs.realWeightSlice k).map ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ j) ≤
      mhs.realWeightSlice (k - 2 * (j : ℤ)) := by
  rw [MixedHodgeStructure.realWeightSlice, Submodule.map_iSup]
  refine iSup_le fun pq ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hpq ↦ ?_
  exact (hL.map_realSplitting_monodromy_pow_le j pq.1 pq.2).trans
    (mhs.realSplitting_le_realWeightSlice (by omega))

private lemma injective_monodromy_pow_on_realPrimSlice
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}) :
    Function.Injective
      (((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ ij.1.2).comp
        (mhs.realPrimSlice N w₀ ij.1.1).subtype) := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  rcases ij with ⟨⟨r, j⟩, hjr⟩
  dsimp only at hjr ⊢
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hu
  set uE : mhs.realWeightSlice (w₀ + r) := ⟨u.1, u.2.1⟩
  have hmap := hL.isMonodromyWeightFiltration_WC.map_le
  have hgrad : Module.End.weightFiltrationGradedMap Nℂ mhs.WC j (w₀ + r)
      (w₀ + (r : ℤ) - 2 * (j : ℤ))
      (Module.End.map_pow_le_of_map_sub_two_le hmap j (by omega))
      (Module.End.map_pow_le_of_map_sub_two_le hmap j (by omega))
      (mhs.realWeightSliceEquivGraded (w₀ + r) uE) = 0 := by
    change Module.End.weightFiltrationGradedMap Nℂ mhs.WC j (w₀ + r)
      (w₀ + (r : ℤ) - 2 * (j : ℤ)) _ _ (Submodule.Quotient.mk ⟨u.1, _⟩) = 0
    rw [Module.End.weightFiltrationGradedMap_mk, Submodule.Quotient.mk_eq_zero]
    change (Nℂ ^ j) u.1 ∈ mhs.WC _
    rw [hu]; exact zero_mem _
  have hinj := hL.isMonodromyWeightFiltration_WC.injective_weightFiltrationGradedMap hjr rfl
    (Module.End.map_pow_le_of_map_sub_two_le hmap j (by omega))
    (Module.End.map_pow_le_of_map_sub_two_le hmap j (by omega))
  have huE0 : uE = 0 := (mhs.realWeightSliceEquivGraded (w₀ + r)).injective
    (hinj (hgrad.trans (map_zero _).symm))
  have hu1 : u.1 = 0 := congrArg Subtype.val huE0
  exact Subtype.ext hu1

private noncomputable def realPrimStringEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}) :
    mhs.realPrimSlice N w₀ ij.1.1 ≃ₗ[ℂ] mhs.realStringSummand N w₀ ij :=
  LinearEquiv.ofBijective
    ((((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ ij.1.2).comp
      (mhs.realPrimSlice N w₀ ij.1.1).subtype).codRestrict (mhs.realStringSummand N w₀ ij)
      fun u ↦ ⟨u.1, u.2, rfl⟩)
    ⟨fun _ _ huv ↦ hL.injective_monodromy_pow_on_realPrimSlice ij (congrArg Subtype.val huv),
      fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩⟩

private lemma realPrimStringEquiv_apply_coe (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}) (u : mhs.realPrimSlice N w₀ ij.1.1) :
    ((hL.realPrimStringEquiv ij u : mhs.realStringSummand N w₀ ij) : Vℂ) =
      ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ ij.1.2) u.1 := rfl

private lemma realStringSummand_eq_comap_lefschetzSummand
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (k : ℤ) (j : {j : ℕ // w₀ ≤ k + (j : ℤ)}) :
    let r : ℕ := (k + 2 * (j.1 : ℤ) - w₀).toNat
    mhs.realStringSummand N w₀ ⟨(r, j.1), by have := j.2; omega⟩ =
      ((Module.End.lefschetzSummand (rationalMapToComplex hℚ hℂ hℚ hℂ N) mhs.WC
          hL.isMonodromyWeightFiltration_WC.map_le w₀ k j.1).map
        (mhs.realWeightSliceEquivGraded k).symm.toLinearMap).map
        (mhs.realWeightSlice k).subtype := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  intro r
  have hwr : w₀ + (r : ℤ) = k + 2 * (j.1 : ℤ) := by have := j.2; omega
  have hwk : w₀ + (r : ℤ) - 2 * (j.1 : ℤ) = k := by omega
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hxE : (Nℂ ^ j.1) u ∈ mhs.realWeightSlice k := by
      have hxE' := hL.map_realWeightSlice_monodromy_pow_le j.1 (w₀ + r) ⟨u, hu.1, rfl⟩
      rwa [hwk] at hxE'
    refine ⟨⟨(Nℂ ^ j.1) u, hxE⟩, ⟨mhs.realWeightSliceEquivGraded k ⟨(Nℂ ^ j.1) u, hxE⟩, ?_,
      (mhs.realWeightSliceEquivGraded k).symm_apply_apply _⟩, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_lefschetzSummand_iff]
    let u_cast : LinearMap.filtrationGraded mhs.WC (k + 2 * (j.1 : ℤ)) :=
      Submodule.Quotient.mk ⟨u, hwr ▸ mhs.realWeightSlice_le_WC (w₀ + r) hu.1⟩
    refine ⟨u_cast, ?_, ?_⟩
    · rw [Module.End.mem_primitiveGraded_iff]
      split_ifs with hlt
      · exfalso; have := j.2; omega
      · have hr_eq : (k + 2 * (j.1 : ℤ) - w₀).toNat + 1 = r + 1 := rfl
        dsimp only [u_cast]
        rw [Module.End.weightFiltrationGradedPow_mk, Submodule.Quotient.mk_eq_zero,
          Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
        change (Nℂ ^ ((k + 2 * (j.1 : ℤ) - w₀).toNat + 1)) u ∈ mhs.WC _
        have hu0 : (Nℂ ^ (r + 1)) u = 0 := hu.2
        rw [hr_eq, hu0]; exact zero_mem _
    · rw [mhs.realWeightSliceEquivGraded_apply]
      dsimp only [u_cast]
      rw [Module.End.weightFiltrationGradedMap_mk]
  · rintro ⟨⟨_, hxE⟩, ⟨q, hq, hq_eq⟩, rfl⟩
    have hq' : mhs.realWeightSliceEquivGraded k ⟨_, hxE⟩ = q := by
      rw [← hq_eq]; exact (mhs.realWeightSliceEquivGraded k).apply_symm_apply q
    rw [SetLike.mem_coe, Module.End.mem_lefschetzSummand_iff] at hq
    obtain ⟨v, hv, hv_map⟩ := hq
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    let v_wr : LinearMap.filtrationGraded mhs.WC (w₀ + r) :=
      Submodule.Quotient.mk ⟨z, hwr.symm ▸ hz⟩
    let uE := (mhs.realWeightSliceEquivGraded (w₀ + r)).symm v_wr
    have hv_eq : (Submodule.Quotient.mk ⟨z, hz⟩ :
        LinearMap.filtrationGraded mhs.WC (k + 2 * (j.1 : ℤ))) =
        Submodule.Quotient.mk ⟨uE.1, hwr ▸ mhs.realWeightSlice_le_WC (w₀ + r) uE.2⟩ := by
      have happ : mhs.realWeightSliceEquivGraded (w₀ + r) uE = v_wr :=
        (mhs.realWeightSliceEquivGraded (w₀ + r)).apply_symm_apply v_wr
      rw [mhs.realWeightSliceEquivGraded_apply] at happ
      dsimp only [v_wr] at happ
      rw [Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.coe_sub] at happ ⊢
      change z - uE.1 ∈ mhs.WC (k + 2 * (j.1 : ℤ) - 1)
      rw [← hwr]
      simpa only [neg_sub] using neg_mem happ
    have hu_prim : uE.1 ∈ mhs.realPrimSlice N w₀ r := by
      rw [Module.End.mem_primitiveGraded_iff, hv_eq] at hv
      have hnot : ¬ k + 2 * (j.1 : ℤ) < w₀ := by have := j.2; omega
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
        Module.End.weightFiltrationGradedPow_mk, Submodule.Quotient.mk_eq_zero,
        Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hv
      have hr_eq : (k + 2 * (j.1 : ℤ) - w₀).toNat = r := rfl
      refine ⟨uE.2, ?_⟩
      have hE : (Nℂ ^ (r + 1)) uE.1 ∈ mhs.realWeightSlice (w₀ + (r : ℤ) - 2 * ↑(r + 1)) :=
        hL.map_realWeightSlice_monodromy_pow_le (r + 1) (w₀ + r) ⟨uE.1, uE.2, rfl⟩
      have hW : (Nℂ ^ (r + 1)) uE.1 ∈ mhs.WC (w₀ + (r : ℤ) - 2 * ↑(r + 1) - 1) := by
        have hv' : (Nℂ ^ ((k + 2 * (j.1 : ℤ) - w₀).toNat + 1)) uE.1 ∈
            mhs.WC (k + 2 * (j.1 : ℤ) - 2 * ↑((k + 2 * (j.1 : ℤ) - w₀).toNat + 1) - 1) := hv
        rw [hr_eq, ← hwr] at hv'
        exact hv'
      exact (Submodule.mem_bot ℂ).1
        ((mhs.disjoint_realWeightSlice_WC_sub_one _).le_bot ⟨hE, hW⟩)
    refine ⟨uE.1, hu_prim, ?_⟩
    have hxE_u : (Nℂ ^ j.1) uE.1 ∈ mhs.realWeightSlice k := by
      have hxE' := hL.map_realWeightSlice_monodromy_pow_le j.1 (w₀ + r) ⟨uE.1, uE.2, rfl⟩
      rwa [hwk] at hxE'
    have hmap_eq : mhs.realWeightSliceEquivGraded k ⟨(Nℂ ^ j.1) uE.1, hxE_u⟩ =
        mhs.realWeightSliceEquivGraded k ⟨_, hxE⟩ := by
      rw [hq', ← hv_map, hv_eq, mhs.realWeightSliceEquivGraded_apply,
        Module.End.weightFiltrationGradedMap_mk]
    exact congrArg Subtype.val ((mhs.realWeightSliceEquivGraded k).injective hmap_eq)

private lemma isInternal_realStringSummand (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    DirectSum.IsInternal (mhs.realStringSummand N w₀) := by
  classical
  let σ : ((k : ℤ) × {j : ℕ // w₀ ≤ k + (j : ℤ)}) ≃ {rj : ℕ × ℕ // rj.2 ≤ rj.1} :=
    { toFun := fun ⟨k, j⟩ ↦ ⟨((k + 2 * (j.1 : ℤ) - w₀).toNat, j.1), by have := j.2; omega⟩
      invFun := fun ⟨⟨r, j⟩, hjr⟩ ↦ ⟨w₀ + (r : ℤ) - 2 * (j : ℤ), ⟨j, by omega⟩⟩
      left_inv := fun ⟨k, ⟨j, hj⟩⟩ ↦ Sigma.ext (by dsimp only; omega)
        ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; omega)).2 rfl)
      right_inv := fun ⟨⟨r, j⟩, hjr⟩ ↦ Subtype.ext (Prod.ext (by dsimp only; omega) rfl) }
  let fam : ((k : ℤ) × {j : ℕ // w₀ ≤ k + (j : ℤ)}) → Submodule ℂ Vℂ :=
    fun kj ↦ mhs.realStringSummand N w₀ (σ kj)
  have hslice (k : ℤ) : iSupIndep (fun j : {j : ℕ // w₀ ≤ k + (j : ℤ)} ↦ fam ⟨k, j⟩) ∧
      (⨆ j : {j : ℕ // w₀ ≤ k + (j : ℤ)}, fam ⟨k, j⟩) = mhs.realWeightSlice k := by
    have hint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (hL.isMonodromyWeightFiltration_WC.isInternal_lefschetzSummand k)
    have hfam_eq : (fun j : {j : ℕ // w₀ ≤ k + (j : ℤ)} ↦ fam ⟨k, j⟩) = fun j ↦
        ((Module.End.lefschetzSummand (rationalMapToComplex hℚ hℂ hℚ hℂ N) mhs.WC
          hL.isMonodromyWeightFiltration_WC.map_le w₀ k j.1).map
          (mhs.realWeightSliceEquivGraded k).symm.toLinearMap).map
          (mhs.realWeightSlice k).subtype :=
      funext fun j ↦ hL.realStringSummand_eq_comap_lefschetzSummand k j
    rw [hfam_eq]
    have hinj : Function.Injective ((mhs.realWeightSlice k).subtype ∘ₗ
        (mhs.realWeightSliceEquivGraded k).symm.toLinearMap) :=
      (Submodule.injective_subtype _).comp (mhs.realWeightSliceEquivGraded k).symm.injective
    simp_rw [← Submodule.map_comp]
    refine ⟨LinearMap.iSupIndep_map _ hinj hint.1, ?_⟩
    rw [← Submodule.map_iSup, hint.2, Submodule.map_comp, Submodule.map_top,
      LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hintE := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    mhs.isInternal_realWeightSlice
  have hfam_top : (⨆ kj, fam kj) = ⊤ := by
    rw [iSup_sigma]
    simp_rw [(hslice _).2]
    exact hintE.2
  have hfam_indep : iSupIndep fam := by
    rintro ⟨k₀, j₀⟩
    rw [disjoint_iff_inf_le]
    rintro x ⟨hx₀, hx_other⟩
    have hsplit : (⨆ (kj : (k : ℤ) × {j : ℕ // w₀ ≤ k + (j : ℤ)}) (_ : kj ≠ ⟨k₀, j₀⟩), fam kj) ≤
        (⨆ (j : {j : ℕ // w₀ ≤ k₀ + (j : ℤ)}) (_ : j ≠ j₀), fam ⟨k₀, j⟩) ⊔
          ⨆ (k : ℤ) (_ : k ≠ k₀), mhs.realWeightSlice k := by
      refine iSup₂_le fun ⟨k, j⟩ hne ↦ ?_
      by_cases hk : k = k₀
      · subst hk
        have hj : j ≠ j₀ := fun h ↦ hne (congrArg (Sigma.mk k) h)
        exact le_sup_of_le_left (le_iSup₂_of_le j hj le_rfl)
      · exact le_sup_of_le_right
          (le_iSup₂_of_le k hk ((le_iSup (fun j' ↦ fam ⟨k, j'⟩) j).trans_eq (hslice k).2))
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hsplit hx_other)
    have hxE₀ : y + z ∈ mhs.realWeightSlice k₀ :=
      (le_iSup (fun j ↦ fam ⟨k₀, j⟩) j₀).trans_eq (hslice k₀).2 hx₀
    have hyE₀ : y ∈ mhs.realWeightSlice k₀ :=
      ((iSup₂_le fun j _ ↦ le_iSup (fun j' ↦ fam ⟨k₀, j'⟩) j).trans_eq (hslice k₀).2) hy
    have hz0 : z = 0 := (Submodule.mem_bot ℂ).1 ((hintE.1 k₀).le_bot
      ⟨(show z = (y + z) - y by abel) ▸ sub_mem hxE₀ hyE₀, hz⟩)
    subst hz0
    rw [add_zero] at hx₀ ⊢
    exact ((hslice k₀).1 j₀).le_bot ⟨hx₀, hy⟩
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro ij
    have h1 := hfam_indep (σ.symm ij)
    refine Disjoint.mono ?_ (iSup₂_le fun ij' hij' ↦ ?_) h1
    · change mhs.realStringSummand N w₀ ij ≤ mhs.realStringSummand N w₀ (σ (σ.symm ij))
      rw [σ.apply_symm_apply]
    · refine le_iSup₂_of_le (σ.symm ij') (fun h ↦ hij' (by simpa using congrArg σ h)) ?_
      change mhs.realStringSummand N w₀ ij' ≤ mhs.realStringSummand N w₀ (σ (σ.symm ij'))
      rw [σ.apply_symm_apply]
  · refine top_unique ?_
    rw [← hfam_top]
    exact iSup_le fun kj ↦ le_iSup (mhs.realStringSummand N w₀) (σ kj)

private noncomputable def realStringEquiv (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (⨁ ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}, mhs.realStringSummand N w₀ ij) ≃ₗ[ℂ] Vℂ :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (mhs.realStringSummand N w₀))
    hL.isInternal_realStringSummand

private noncomputable def cksRaisingOnSummand (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}) : mhs.realStringSummand N w₀ ij →ₗ[ℂ] Vℂ :=
  if ij.1.2 = 0 then 0
  else ((ij.1.2 * (ij.1.1 + 1 - ij.1.2) : ℕ) : ℂ) •
    ((((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ (ij.1.2 - 1)).comp
      (mhs.realPrimSlice N w₀ ij.1.1).subtype) ∘ₗ (hL.realPrimStringEquiv ij).symm.toLinearMap)

/-- **Cattani–Kaplan–Schmid real Lefschetz raising operator** `N₁⁺ : Module.End ℂ Vℂ` attached to a
polarized limiting mixed Hodge structure `hL`. -/
noncomputable def cksRaisingN (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) : Module.End ℂ Vℂ :=
  (DirectSum.toModule ℂ _ Vℂ hL.cksRaisingOnSummand) ∘ₗ hL.realStringEquiv.symm.toLinearMap

private lemma cksRaisingN_apply_pow_of_mem_realPrimSlice
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) {r j : ℕ} (hjr : j ≤ r) {u : Vℂ}
    (hu : u ∈ mhs.realPrimSlice N w₀ r) :
    hL.cksRaisingN (((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ j) u) =
      if j = 0 then 0
      else ((j * (r + 1 - j) : ℕ) : ℂ) •
        ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ (j - 1)) u := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  let ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1} := ⟨(r, j), hjr⟩
  have hx : (Nℂ ^ j) u ∈ mhs.realStringSummand N w₀ ij := ⟨u, hu, rfl⟩
  have hsymm : hL.realStringEquiv.symm ((Nℂ ^ j) u) =
      DirectSum.of (fun kl ↦ mhs.realStringSummand N w₀ kl) ij ⟨(Nℂ ^ j) u, hx⟩ := by
    apply hL.realStringEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (fun kl ↦ mhs.realStringSummand N w₀ kl) ij
      ⟨(Nℂ ^ j) u, hx⟩).symm
  have hprim_eq : (hL.realPrimStringEquiv ij).symm ⟨(Nℂ ^ j) u, hx⟩ = ⟨u, hu⟩ := by
    apply (hL.realPrimStringEquiv ij).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (hL.realPrimStringEquiv_apply_coe ij ⟨u, hu⟩).symm
  rw [cksRaisingN, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    ← DirectSum.lof_eq_of (R := ℂ), DirectSum.toModule_lof, cksRaisingOnSummand]
  change (if j = 0 then (0 : mhs.realStringSummand N w₀ ij →ₗ[ℂ] Vℂ) else _) ⟨(Nℂ ^ j) u, hx⟩ = _
  split_ifs with hj0
  · rfl
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hprim_eq,
      Submodule.subtype_apply]
    rfl

private lemma ext_of_realPrimString (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {σ : ℂ →+* ℂ} {f g : Vℂ →ₛₗ[σ] M}
    (h : ∀ (r j : ℕ), j ≤ r → ∀ u ∈ mhs.realPrimSlice N w₀ r,
      f (((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ j) u) =
        g (((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ j) u)) : f = g := by
  suffices htop : (⊤ : Submodule ℂ Vℂ) ≤ LinearMap.ker (f - g) by
    ext x; exact sub_eq_zero.1 (htop Submodule.mem_top)
  have hsup : (⨆ ij : {rj : ℕ × ℕ // rj.2 ≤ rj.1}, mhs.realStringSummand N w₀ ij) = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      hL.isInternal_realStringSummand).2
  rw [← hsup]
  refine iSup_le fun ⟨⟨r, j⟩, hjr⟩ ↦ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, h r j hjr u hu, sub_self]

private lemma realPrimSlice_eq_iSup_realSplitting (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (r : ℕ) :
    mhs.realPrimSlice N w₀ r = ⨆ (ab : ℤ × ℤ) (_ : ab.1 + ab.2 = w₀ + r),
      mhs.realSplitting ab.1 ab.2 ⊓
        LinearMap.ker ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ (r + 1)) := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  refine le_antisymm ?_ (iSup₂_le fun ab hab ↦
    inf_le_inf (mhs.realSplitting_le_realWeightSlice hab) le_rfl)
  rintro x ⟨hxE, hxK⟩
  obtain ⟨s, hs⟩ := mhs.cksRealSplitting.exists_finset_sum_deligneProj x
  have hproj_zero : ∀ ab : ℤ × ℤ, ab.1 + ab.2 ≠ w₀ + (r : ℤ) →
      mhs.cksRealSplitting.deligneProj ab.1 ab.2 x = 0 := fun ab hab ↦ by
    have hle : mhs.realWeightSlice (w₀ + r) ≤
        LinearMap.ker (mhs.cksRealSplitting.deligneProj ab.1 ab.2) := by
      refine iSup₂_le fun cd hcd y hy ↦ ?_
      rw [← mhs.cksRealSplitting_deligneSplitting] at hy
      exact mhs.cksRealSplitting.deligneProj_of_mem_ne (fun h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact hab (by rw [← h1, ← h2]; exact hcd)) hy
    exact hle hxE
  have hproj_ker : ∀ ab : ℤ × ℤ,
      (Nℂ ^ (r + 1)) (mhs.cksRealSplitting.deligneProj ab.1 ab.2 x) = 0 := fun ab ↦ by
    have hzero : mhs.cksRealSplitting.deligneProj (ab.1 - (r + 1 : ℕ)) (ab.2 - (r + 1 : ℕ))
        ((Nℂ ^ (r + 1)) x) = 0 := by
      rw [LinearMap.mem_ker.1 hxK, map_zero]
    rw [← hs, map_sum, map_sum] at hzero
    have hterm : ∀ cd : ℤ × ℤ,
        mhs.cksRealSplitting.deligneProj (ab.1 - (r + 1 : ℕ)) (ab.2 - (r + 1 : ℕ))
          ((Nℂ ^ (r + 1)) (mhs.cksRealSplitting.deligneProj cd.1 cd.2 x)) =
          if cd = ab then (Nℂ ^ (r + 1)) (mhs.cksRealSplitting.deligneProj ab.1 ab.2 x)
          else 0 := fun cd ↦ by
      have hcd_mem : (Nℂ ^ (r + 1)) (mhs.cksRealSplitting.deligneProj cd.1 cd.2 x) ∈
          mhs.cksRealSplitting.deligneSplitting (cd.1 - (r + 1 : ℕ)) (cd.2 - (r + 1 : ℕ)) := by
        rw [mhs.cksRealSplitting_deligneSplitting]
        refine hL.map_realSplitting_monodromy_pow_le (r + 1) cd.1 cd.2 ⟨_, ?_, rfl⟩
        rw [← mhs.cksRealSplitting_deligneSplitting]
        exact mhs.cksRealSplitting.deligneProj_mem cd.1 cd.2 x
      split_ifs with hcd
      · subst hcd; exact mhs.cksRealSplitting.deligneProj_of_mem hcd_mem
      · refine mhs.cksRealSplitting.deligneProj_of_mem_ne ?_ hcd_mem
        intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact hcd (Prod.ext (by omega) (by omega))
    simp_rw [hterm] at hzero
    by_cases hab_mem : ab ∈ s
    · simpa [hab_mem] using hzero
    · by_cases hab_sum : ab.1 + ab.2 = w₀ + (r : ℤ)
      · have hnot : ∑ cd ∈ s, (if cd = ab then
            mhs.cksRealSplitting.deligneProj cd.1 cd.2 x else 0) = 0 :=
          Finset.sum_eq_zero fun cd hcd ↦ by
            split_ifs with h
            · exact absurd (h ▸ hcd) hab_mem
            · rfl
        have hproj_self : mhs.cksRealSplitting.deligneProj ab.1 ab.2 x = 0 := by
          conv_lhs => rw [← hs, map_sum]
          rw [← hnot]
          refine Finset.sum_congr rfl fun cd _ ↦ ?_
          split_ifs with hcd
          · subst hcd; exact mhs.cksRealSplitting.deligneProj_idem _ _ _
          · exact mhs.cksRealSplitting.deligneProj_of_mem_ne hcd
              (mhs.cksRealSplitting.deligneProj_mem _ _ _)
        rw [hproj_self, map_zero]
      · rw [hproj_zero ab hab_sum, map_zero]
  rw [← hs]
  refine Submodule.sum_mem _ fun ab _ ↦ ?_
  by_cases hab : ab.1 + ab.2 = w₀ + (r : ℤ)
  · have hle_ab : mhs.realSplitting ab.1 ab.2 ⊓ LinearMap.ker (Nℂ ^ (r + 1)) ≤
        ⨆ (cd : ℤ × ℤ) (_ : cd.1 + cd.2 = w₀ + r),
          mhs.realSplitting cd.1 cd.2 ⊓ LinearMap.ker (Nℂ ^ (r + 1)) :=
      le_iSup₂_of_le ab hab le_rfl
    refine hle_ab ⟨?_, hproj_ker ab⟩
    rw [← mhs.cksRealSplitting_deligneSplitting]
    exact mhs.cksRealSplitting.deligneProj_mem ab.1 ab.2 x
  · rw [hproj_zero ab hab]; exact zero_mem _

/-- `hL.cksRaisingN` has bidegree `(1, 1)` on `mhs.realSplitting`: it maps `mhs.realSplitting p q`
into `mhs.realSplitting (p + 1) (q + 1)`. -/
theorem map_realSplitting_cksRaisingN_le (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (p q : ℤ) :
    (mhs.realSplitting p q).map hL.cksRaisingN ≤ mhs.realSplitting (p + 1) (q + 1) := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  have hcomm : mhs.cksRealSplitting.deligneProj (p + 1) (q + 1) ∘ₗ hL.cksRaisingN =
      hL.cksRaisingN ∘ₗ mhs.cksRealSplitting.deligneProj p q := by
    refine hL.ext_of_realPrimString fun r j hjr u hu ↦ ?_
    have hle : mhs.realPrimSlice N w₀ r ≤ LinearMap.ker
        ((mhs.cksRealSplitting.deligneProj (p + 1) (q + 1) ∘ₗ hL.cksRaisingN -
          hL.cksRaisingN ∘ₗ mhs.cksRealSplitting.deligneProj p q) ∘ₗ (Nℂ ^ j)) := by
      rw [hL.realPrimSlice_eq_iSup_realSplitting r]
      refine iSup₂_le fun ab hab v hv ↦ ?_
      have hv_prim : v ∈ mhs.realPrimSlice N w₀ r :=
        ⟨mhs.realSplitting_le_realWeightSlice hab hv.1, hv.2⟩
      have hvj : (Nℂ ^ j) v ∈ mhs.cksRealSplitting.deligneSplitting (ab.1 - j) (ab.2 - j) := by
        rw [mhs.cksRealSplitting_deligneSplitting]
        exact hL.map_realSplitting_monodromy_pow_le j ab.1 ab.2 ⟨v, hv.1, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr hv_prim]
      by_cases hpq : (ab.1 - (j : ℤ), ab.2 - (j : ℤ)) = (p, q)
      · rcases Prod.mk.inj hpq with ⟨hp_eq, hq_eq⟩
        rw [hp_eq, hq_eq] at hvj
        rw [mhs.cksRealSplitting.deligneProj_of_mem hvj,
          hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr hv_prim]
        split_ifs with hj0
        · simp
        · have hvj1 : (Nℂ ^ (j - 1)) v ∈
              mhs.cksRealSplitting.deligneSplitting (p + 1) (q + 1) := by
            have hp1 : ab.1 - ((j - 1 : ℕ) : ℤ) = p + 1 := by omega
            have hq1 : ab.2 - ((j - 1 : ℕ) : ℤ) = q + 1 := by omega
            rw [← hp1, ← hq1, mhs.cksRealSplitting_deligneSplitting]
            exact hL.map_realSplitting_monodromy_pow_le (j - 1) ab.1 ab.2 ⟨v, hv.1, rfl⟩
          rw [map_smul, mhs.cksRealSplitting.deligneProj_of_mem hvj1, sub_self]
      · rw [mhs.cksRealSplitting.deligneProj_of_mem_ne hpq hvj, map_zero, sub_zero]
        split_ifs with hj0
        · simp
        · have hvj1 : (Nℂ ^ (j - 1)) v ∈ mhs.cksRealSplitting.deligneSplitting
              (ab.1 - ((j - 1 : ℕ) : ℤ)) (ab.2 - ((j - 1 : ℕ) : ℤ)) := by
            rw [mhs.cksRealSplitting_deligneSplitting]
            exact hL.map_realSplitting_monodromy_pow_le (j - 1) ab.1 ab.2 ⟨v, hv.1, rfl⟩
          rw [map_smul, mhs.cksRealSplitting.deligneProj_of_mem_ne ?_ hvj1, smul_zero]
          intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact hpq (Prod.ext (by omega) (by omega))
    exact sub_eq_zero.1 (hle hu)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ mhs.cksRealSplitting.deligneSplitting p q := by
    rwa [mhs.cksRealSplitting_deligneSplitting]
  have heq : hL.cksRaisingN x = mhs.cksRealSplitting.deligneProj (p + 1) (q + 1)
      (hL.cksRaisingN x) := by
    conv_lhs => rw [← mhs.cksRealSplitting.deligneProj_of_mem hx']
    simpa only [LinearMap.comp_apply] using (LinearMap.congr_fun hcomm x).symm
  rw [heq, ← mhs.cksRealSplitting_deligneSplitting]
  exact mhs.cksRealSplitting.deligneProj_mem (p + 1) (q + 1) (hL.cksRaisingN x)

private lemma latticeConj_pow_monodromy (n : ℕ) (x : Vℂ) :
    ((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ n) (latticeConj hℂ x) =
      latticeConj hℂ (((rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) ^ n) x) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ih, rationalMapToComplex_commutes_conj]

/-- `hL.cksRaisingN` commutes with `latticeConj hℂ` (`cksRaisingN` is real). -/
theorem cksRaisingN_latticeConj (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (x : Vℂ) :
    hL.cksRaisingN (latticeConj hℂ x) = latticeConj hℂ (hL.cksRaisingN x) := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  have heq : hL.cksRaisingN.comp (latticeConj hℂ) = (latticeConj hℂ).comp hL.cksRaisingN := by
    refine hL.ext_of_realPrimString fun r j hjr u hu ↦ ?_
    have huc : latticeConj hℂ u ∈ mhs.realPrimSlice N w₀ r := by
      refine ⟨?_, ?_⟩
      · rw [← mhs.map_latticeConj_realWeightSlice (w₀ + r)]
        exact ⟨u, hu.1, rfl⟩
      · change (Nℂ ^ (r + 1)) (latticeConj hℂ u) = 0
        rw [latticeConj_pow_monodromy, LinearMap.mem_ker.1 hu.2, map_zero]
    simp only [LinearMap.comp_apply, ← latticeConj_pow_monodromy j u,
      hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr huc,
      hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr hu]
    split_ifs with hj0
    · simp
    · rw [map_smulₛₗ, map_natCast, latticeConj_pow_monodromy]
  exact LinearMap.congr_fun heq x

private lemma realWeightSlice_orthogonal_of_ne (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    {k l : ℤ} (hkl : k + l ≠ 2 * w₀) {x y : Vℂ}
    (hx : x ∈ mhs.realWeightSlice k) (hy : y ∈ mhs.realWeightSlice l) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  have hle : mhs.realWeightSlice k ≤ LinearMap.ker (LinearMap.flip Qℂ y) := by
    refine iSup₂_le fun pq hpq u hu ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.flip_apply]
    have hle' : mhs.realWeightSlice l ≤ LinearMap.ker (Qℂ u) :=
      iSup₂_le fun rs hrs v hv ↦
        hL.realSplitting_orthogonal_of_ne pq.1 pq.2 rs.1 rs.2
          (fun h ↦ hkl (by rcases Prod.mk.inj h with ⟨h1, h2⟩; omega)) hu hv
    exact hle' hy
  exact hle hx

private lemma end_pow_apply_eq_zero_of_le {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Module.End ℂ M) {a b : ℕ} (hab : a ≤ b) {x : M} (hx : (f ^ a) x = 0) :
    (f ^ b) x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply, hx, map_zero]

/-- `hL.cksRaisingN` is an infinitesimal isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem isInfinitesimalIsometry_cksRaisingN (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry hL.cksRaisingN := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  have hN_iso : Qℂ.IsInfinitesimalIsometry Nℂ := by
    rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
    intro a b
    obtain ⟨t₁, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective a
    obtain ⟨t₂, rfl⟩ := (rationalToComplexLinearEquiv hℚ hℂ).surjective b
    induction t₁ using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
      rw [add_add_add_comm, hx₁, hx₂, add_zero]
    | tmul z₁ u₁ =>
      induction t₂ using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add] at hy₁ hy₂ ⊢
        rw [add_add_add_comm, hy₁, hy₂, add_zero]
      | tmul z₂ u₂ =>
        rw [rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
          rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
          ratBilinFormToComplex_apply_tmul, ratBilinFormToComplex_apply_tmul, ← mul_add,
          ← Rat.cast_add, LinearMap.BilinForm.isInfinitesimalIsometry_iff.1
            hL.infinitesimal_isometry u₁ u₂, Rat.cast_zero, mul_zero]
  rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
  have hbilin : Qℂ.compl₁₂ hL.cksRaisingN LinearMap.id +
      Qℂ.compl₁₂ LinearMap.id hL.cksRaisingN = 0 := by
    refine hL.ext_of_realPrimString fun r j hjr u hu ↦ ?_
    refine hL.ext_of_realPrimString fun r' j' hjr' v hv ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr hu,
      hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr' hv]
    by_cases hsum : (r : ℤ) + (r' : ℤ) + 2 = 2 * ((j : ℤ) + (j' : ℤ))
    · rcases lt_trichotomy r r' with hlt | rfl | hgt
      · have h1 : Qℂ (if j = 0 then 0 else ((j * (r + 1 - j) : ℕ) : ℂ) • (Nℂ ^ (j - 1)) u)
            ((Nℂ ^ j') v) = 0 := by
          split_ifs with hj0
          · simp
          · have hzero : (Nℂ ^ ((j - 1) + j')) u = 0 :=
              end_pow_apply_eq_zero_of_le Nℂ (by omega) (LinearMap.mem_ker.1 hu.2)
            rw [LinearMap.BilinForm.smul_left, hN_iso.apply_pow_shift_left (j - 1) j' u v,
              hzero, map_zero, LinearMap.zero_apply, mul_zero, mul_zero]
        have h2 : Qℂ ((Nℂ ^ j) u)
            (if j' = 0 then 0 else ((j' * (r' + 1 - j') : ℕ) : ℂ) • (Nℂ ^ (j' - 1)) v) = 0 := by
          split_ifs with hj'0
          · simp
          · have hzero' : (Nℂ ^ (j + (j' - 1))) u = 0 :=
              end_pow_apply_eq_zero_of_le Nℂ (by omega) (LinearMap.mem_ker.1 hu.2)
            rw [map_smul, smul_eq_mul, hN_iso.apply_pow_shift_left j (j' - 1) u v, hzero',
              map_zero, LinearMap.zero_apply, mul_zero, mul_zero]
        rw [h1, h2, add_zero]
      · have hj_pos : j ≠ 0 := by omega
        have hj'_pos : j' ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj_pos,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hj'_pos,
          LinearMap.BilinForm.smul_left, map_smul, smul_eq_mul]
        have hj'_eq : j' = r + 1 - j := by omega
        have hsub_eq : r + 1 - j' = j := by omega
        have hcoef_nat : j' * (r + 1 - j') = j * (r + 1 - j) := by
          rw [hsub_eq, hj'_eq, mul_comm]
        have hcoef : ((j' * (r + 1 - j') : ℕ) : ℂ) = ((j * (r + 1 - j) : ℕ) : ℂ) :=
          congrArg Nat.cast hcoef_nat
        have hexp1 : (j - 1) + j' = r := by omega
        have hexp2 : j + (j' - 1) = r := by omega
        have hj_succ : j = (j - 1) + 1 := by omega
        rw [hcoef, hN_iso.apply_pow_shift_right (j - 1) j' u v,
          hN_iso.apply_pow_shift_right j (j' - 1) u v, hexp1, hexp2]
        have hsign : (-1 : ℂ) ^ j = -((-1 : ℂ) ^ (j - 1)) := by
          conv_lhs => rw [hj_succ]
          rw [pow_succ]
          ring
        rw [hsign]
        ring
      · have h1 : Qℂ (if j = 0 then 0 else ((j * (r + 1 - j) : ℕ) : ℂ) • (Nℂ ^ (j - 1)) u)
            ((Nℂ ^ j') v) = 0 := by
          split_ifs with hj0
          · simp
          · have hzero : (Nℂ ^ ((j - 1) + j')) v = 0 :=
              end_pow_apply_eq_zero_of_le Nℂ (by omega) (LinearMap.mem_ker.1 hv.2)
            rw [LinearMap.BilinForm.smul_left, hN_iso.apply_pow_shift_right (j - 1) j' u v,
              hzero, map_zero, mul_zero, mul_zero]
        have h2 : Qℂ ((Nℂ ^ j) u)
            (if j' = 0 then 0 else ((j' * (r' + 1 - j') : ℕ) : ℂ) • (Nℂ ^ (j' - 1)) v) = 0 := by
          split_ifs with hj'0
          · simp
          · have hzero' : (Nℂ ^ (j + (j' - 1))) v = 0 :=
              end_pow_apply_eq_zero_of_le Nℂ (by omega) (LinearMap.mem_ker.1 hv.2)
            rw [map_smul, smul_eq_mul, hN_iso.apply_pow_shift_right j (j' - 1) u v, hzero',
              map_zero, mul_zero, mul_zero]
        rw [h1, h2, add_zero]
    · have h1 : Qℂ (if j = 0 then 0 else ((j * (r + 1 - j) : ℕ) : ℂ) • (Nℂ ^ (j - 1)) u)
          ((Nℂ ^ j') v) = 0 := by
        split_ifs with hj0
        · simp
        · rw [LinearMap.BilinForm.smul_left]
          have hu_mem := hL.map_realWeightSlice_monodromy_pow_le (j - 1) (w₀ + r) ⟨u, hu.1, rfl⟩
          have hv_mem := hL.map_realWeightSlice_monodromy_pow_le j' (w₀ + r') ⟨v, hv.1, rfl⟩
          rw [hL.realWeightSlice_orthogonal_of_ne (by omega) hu_mem hv_mem, mul_zero]
      have h2 : Qℂ ((Nℂ ^ j) u)
          (if j' = 0 then 0 else ((j' * (r' + 1 - j') : ℕ) : ℂ) • (Nℂ ^ (j' - 1)) v) = 0 := by
        split_ifs with hj'0
        · simp
        · rw [map_smul, smul_eq_mul]
          have hu_mem := hL.map_realWeightSlice_monodromy_pow_le j (w₀ + r) ⟨u, hu.1, rfl⟩
          have hv_mem :=
            hL.map_realWeightSlice_monodromy_pow_le (j' - 1) (w₀ + r') ⟨v, hv.1, rfl⟩
          rw [hL.realWeightSlice_orthogonal_of_ne (by omega) hu_mem hv_mem, mul_zero]
      rw [h1, h2, add_zero]
  intro x y
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.compl₁₂_apply,
    LinearMap.id_apply] using LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y

/-- Commutator relation `⁅mhs.cksGradingY w₀, hL.cksRaisingN⁆ = (2 : ℂ) • hL.cksRaisingN`. -/
theorem lie_cksGradingY_cksRaisingN (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    ⁅mhs.cksGradingY w₀, hL.cksRaisingN⁆ = (2 : ℂ) • hL.cksRaisingN := by
  refine mhs.cksRealSplitting.ext_of_deligneSplitting fun p q x hx ↦ ?_
  rw [mhs.cksRealSplitting_deligneSplitting] at hx
  have hRx : hL.cksRaisingN x ∈ mhs.realSplitting (p + 1) (q + 1) :=
    hL.map_realSplitting_cksRaisingN_le p q ⟨x, hx, rfl⟩
  change mhs.cksGradingY w₀ (hL.cksRaisingN x) - hL.cksRaisingN (mhs.cksGradingY w₀ x) =
    (2 : ℂ) • hL.cksRaisingN x
  rw [mhs.cksGradingY_of_mem w₀ hRx, mhs.cksGradingY_of_mem w₀ hx, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, ← sub_smul]
  congr 1
  push_cast
  ring

/-- Unconditional `𝔰𝔩₂` commutator relation `⁅hL.cksRaisingN, N_ℂ⁆ = mhs.cksGradingY w₀`. -/
theorem lie_cksRaisingN_monodromy (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    ⁅hL.cksRaisingN, (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ)⁆ =
      mhs.cksGradingY w₀ := by
  set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
  refine hL.ext_of_realPrimString fun r j hjr u hu ↦ ?_
  have huj_mem : (Nℂ ^ j) u ∈ mhs.realWeightSlice (w₀ + (r : ℤ) - 2 * (j : ℤ)) :=
    hL.map_realWeightSlice_monodromy_pow_le j (w₀ + r) ⟨u, hu.1, rfl⟩
  change hL.cksRaisingN (Nℂ ((Nℂ ^ j) u)) - Nℂ (hL.cksRaisingN ((Nℂ ^ j) u)) =
    mhs.cksGradingY w₀ ((Nℂ ^ j) u)
  rw [mhs.cksGradingY_of_mem_realWeightSlice w₀ _ huj_mem,
    show Nℂ ((Nℂ ^ j) u) = (Nℂ ^ (j + 1)) u by rw [pow_succ', Module.End.mul_eq_comp]; rfl,
    show w₀ + (r : ℤ) - 2 * (j : ℤ) - w₀ = (r : ℤ) - 2 * (j : ℤ) by omega]
  rcases eq_or_lt_of_le hjr with hj_eq | hjlt
  · subst hj_eq
    rw [LinearMap.mem_ker.1 hu.2, map_zero, zero_sub,
      hL.cksRaisingN_apply_pow_of_mem_realPrimSlice le_rfl hu]
    rcases j with _ | m
    · simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero m), map_smul]
      have hpow : Nℂ ((Nℂ ^ m) u) = (Nℂ ^ (m + 1)) u := by
        rw [pow_succ', Module.End.mul_eq_comp]; rfl
      rw [Nat.add_sub_cancel, hpow, ← neg_smul, ← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [h1, mul_one]
      push_cast; ring
  · rw [hL.cksRaisingN_apply_pow_of_mem_realPrimSlice (by omega : j + 1 ≤ r) hu,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero j), Nat.add_sub_cancel,
      hL.cksRaisingN_apply_pow_of_mem_realPrimSlice hjr hu]
    rcases j with _ | m
    · simp only [↓reduceIte, map_zero, sub_zero, zero_add, one_mul, Nat.add_sub_cancel, pow_zero,
        Module.End.one_eq_id, LinearMap.id_apply, Nat.cast_zero, mul_zero]
      rw [← Int.cast_smul_eq_zsmul ℂ (r : ℤ) u, Int.cast_natCast]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero m), Nat.add_sub_cancel,
        map_smul]
      have hpow : Nℂ ((Nℂ ^ m) u) = (Nℂ ^ (m + 1)) u := by
        rw [pow_succ', Module.End.mul_eq_comp]; rfl
      rw [hpow, ← sub_smul, ← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

/-- **Real `𝔰𝔩₂`-triple theorem**: whenever `N ≠ 0`, `(mhs.cksGradingY w₀, hL.cksRaisingN, N_ℂ)`
forms an `𝔰𝔩₂`-triple in `Module.End ℂ Vℂ`. -/
theorem isSl2Triple_cksGradingY_cksRaisingN (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (hN : N ≠ 0) :
    IsSl2Triple (mhs.cksGradingY w₀) hL.cksRaisingN
      (rationalMapToComplex hℚ hℂ hℚ hℂ N : Module.End ℂ Vℂ) where
  h_ne_zero hY := by
    set Nℂ : Module.End ℂ Vℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
    have hNℂ_ne : Nℂ ≠ 0 := by
      intro h0
      apply hN
      ext v
      rw [LinearMap.zero_apply]
      refine hL.nondegenerate.1 (N v) fun y ↦ ?_
      have hpair : ratBilinFormToComplex hℚ hℂ Q
          (Nℂ (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] v)))
          (rationalToComplexLinearEquiv hℚ hℂ (1 ⊗ₜ[ℚ] y)) = 0 := by
        rw [h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      rw [rationalMapToComplex_rationalToComplexLinearEquiv_tmul,
        ratBilinFormToComplex_apply_tmul, one_mul, one_mul, Rat.cast_eq_zero] at hpair
      exact hpair
    have hlie := hL.lie_cksGradingY_monodromy
    rw [hY, zero_lie, eq_comm, smul_eq_zero] at hlie
    exact hNℂ_ne (hlie.resolve_left (by norm_num))
  lie_e_f := hL.lie_cksRaisingN_monodromy
  lie_h_e_nsmul := by
    rw [hL.lie_cksGradingY_cksRaisingN, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    rw [hL.lie_cksGradingY_monodromy, neg_smul, two_smul, two_nsmul]

end IsPolarizedLimitingMHS

/-! ### 2. Deligne and CKS parity involutions -/

namespace MixedHodgeStructure

/-- **Deligne parity involution** `C̃ : Module.End ℂ Vℂ` acting by `(-1 : ℂ) ^ p` on
`mhs.deligneSplitting p q`. -/
noncomputable def deligneParitySign (mhs : MixedHodgeStructure hℚ hℂ) : Module.End ℂ Vℂ :=
  (DirectSum.toModule ℂ (ℤ × ℤ) Vℂ fun pq ↦
    ((-1 : ℂ) ^ pq.1) • (mhs.deligneSplittingFamily pq).subtype) ∘ₗ
    mhs.deligneEquiv.symm.toLinearMap

/-- `mhs.deligneParitySign` acts as `((-1 : ℂ) ^ p) • x` on `x ∈ mhs.deligneSplitting p q`. -/
theorem deligneParitySign_of_mem (mhs : MixedHodgeStructure hℚ hℂ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.deligneSplitting p q) :
    mhs.deligneParitySign x = ((-1 : ℂ) ^ p) • x := by
  have hx' : x ∈ mhs.deligneSplittingFamily (p, q) := by simpa using hx
  rw [deligneParitySign, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    mhs.deligneEquiv_symm_of_mem hx', ← DirectSum.lof_eq_of (R := ℂ), DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- **Cattani–Kaplan–Schmid parity involution** `C̃₁ : Module.End ℂ Vℂ` acting by `(-1 : ℂ) ^ p`
on `mhs.realSplitting p q`. -/
noncomputable def cksParitySign (mhs : MixedHodgeStructure hℚ hℂ) : Module.End ℂ Vℂ :=
  mhs.cksRealSplitting.deligneParitySign

/-- Definitional relation `mhs.cksParitySign = mhs.cksRealSplitting.deligneParitySign`. -/
theorem cksParitySign_def (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.cksParitySign = mhs.cksRealSplitting.deligneParitySign := by
  rw [cksParitySign]

/-- `mhs.cksParitySign` acts as `((-1 : ℂ) ^ p) • x` on `x ∈ mhs.realSplitting p q`. -/
theorem cksParitySign_of_mem (mhs : MixedHodgeStructure hℚ hℂ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.realSplitting p q) :
    mhs.cksParitySign x = ((-1 : ℂ) ^ p) • x := by
  rw [cksParitySign_def]
  exact mhs.cksRealSplitting.deligneParitySign_of_mem
    (by rwa [mhs.cksRealSplitting_deligneSplitting])

/-- `mhs.cksParitySign` equals `mhs.realSplittingMod.conj mhs.deligneParitySign`
(`Ad(exp(i δ)) C̃`). -/
theorem cksParitySign_eq_conj (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.cksParitySign = mhs.realSplittingMod.conj mhs.deligneParitySign := by
  refine mhs.cksRealSplitting.ext_of_deligneSplitting fun p q x hx ↦ ?_
  rw [mhs.cksRealSplitting_deligneSplitting] at hx
  simp only [mhs.cksParitySign_of_mem hx, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, mhs.deligneParitySign_of_mem ((mhs.mem_realSplitting_iff p q x).1 hx),
    map_smul, mhs.realSplittingMod.apply_symm_apply]

private lemma neg_one_zpow_mul_self (p : ℤ) : ((-1 : ℂ) ^ p) * ((-1 : ℂ) ^ p) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show p + p = 2 * p by omega, zpow_mul]
  norm_num

/-- `mhs.deligneParitySign ^ 2 = 1`. -/
@[simp]
theorem deligneParitySign_sq (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.deligneParitySign ^ 2 = 1 := by
  refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
  rw [sq, Module.End.mul_eq_comp, LinearMap.comp_apply, mhs.deligneParitySign_of_mem hx, map_smul,
    mhs.deligneParitySign_of_mem hx, smul_smul, neg_one_zpow_mul_self, one_smul,
    one_apply_eq_self]

/-- `mhs.cksParitySign ^ 2 = 1`. -/
@[simp]
theorem cksParitySign_sq (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.cksParitySign ^ 2 = 1 := by
  rw [cksParitySign_def]
  exact mhs.cksRealSplitting.deligneParitySign_sq

/-- **Weight-parity conjugation law for `cksParitySign`**: for `x ∈ mhs.realSplitting p q`,
`latticeConj hℂ (mhs.cksParitySign x) =`
`((-1 : ℂ) ^ (p + q)) • mhs.cksParitySign (latticeConj hℂ x)`. -/
theorem latticeConj_cksParitySign_of_mem (mhs : MixedHodgeStructure hℚ hℂ) {p q : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.realSplitting p q) :
    latticeConj hℂ (mhs.cksParitySign x) =
      ((-1 : ℂ) ^ (p + q)) • mhs.cksParitySign (latticeConj hℂ x) := by
  have hxc : latticeConj hℂ x ∈ mhs.realSplitting q p := by
    rw [← mhs.map_latticeConj_realSplitting p q]; exact ⟨x, hx, rfl⟩
  rw [mhs.cksParitySign_of_mem hx, map_smulₛₗ, mhs.cksParitySign_of_mem hxc, smul_smul]
  congr 1
  rw [map_zpow₀, map_neg, map_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_assoc,
    neg_one_zpow_mul_self, mul_one]

/-- On even-weight real splitting pieces (`Even (p + q)`), `cksParitySign` commutes with
`latticeConj hℂ`. -/
theorem latticeConj_cksParitySign_of_even (mhs : MixedHodgeStructure hℚ hℂ) {p q : ℤ}
    (heven : Even (p + q)) {x : Vℂ} (hx : x ∈ mhs.realSplitting p q) :
    latticeConj hℂ (mhs.cksParitySign x) = mhs.cksParitySign (latticeConj hℂ x) := by
  rw [mhs.latticeConj_cksParitySign_of_mem hx, heven.neg_one_zpow, one_smul]

/-- On odd-weight real splitting pieces (`Odd (p + q)`), `cksParitySign` anti-commutes with
`latticeConj hℂ`. -/
theorem latticeConj_cksParitySign_of_odd (mhs : MixedHodgeStructure hℚ hℂ) {p q : ℤ}
    (hodd : Odd (p + q)) {x : Vℂ} (hx : x ∈ mhs.realSplitting p q) :
    latticeConj hℂ (mhs.cksParitySign x) = -mhs.cksParitySign (latticeConj hℂ x) := by
  rw [mhs.latticeConj_cksParitySign_of_mem hx, hodd.neg_one_zpow, neg_one_smul]

/-- When `mhs.cksDelta = 0`, `mhs.cksParitySign` coincides with `mhs.deligneParitySign`. -/
theorem cksParitySign_eq_deligneParitySign_of_cksDelta_eq_zero
    {mhs : MixedHodgeStructure hℚ hℂ} (hδ : mhs.cksDelta = 0) :
    mhs.cksParitySign = mhs.deligneParitySign := by
  have hlog : mhs.realSplittingLog = 0 := by
    rw [← mhs.two_mul_I_smul_cksDelta, hδ, smul_zero]
  have hmod : mhs.realSplittingMod = LinearEquiv.refl ℂ Vℂ := by
    ext x
    rw [mhs.realSplittingMod_apply, ← mhs.exp_smul_realSplittingLog, hlog, smul_zero,
      IsNilpotent.exp_zero, one_apply_eq_self, LinearEquiv.refl_apply]
  rw [mhs.cksParitySign_eq_conj, hmod]
  ext x; rfl

/-- When `mhs.cksDelta = 0`, every complex bilinear form pairs identically against
`deligneParitySign` and `cksParitySign`. -/
theorem bilinForm_cksParitySign_eq_of_cksDelta_eq_zero {mhs : MixedHodgeStructure hℚ hℂ}
    (hδ : mhs.cksDelta = 0) (B : LinearMap.BilinForm ℂ Vℂ) (x y : Vℂ) :
    B x (mhs.cksParitySign y) = B x (mhs.deligneParitySign y) := by
  rw [mhs.cksParitySign_eq_deligneParitySign_of_cksDelta_eq_zero hδ]

end MixedHodgeStructure

/-- On any polarized limiting mixed Hodge structure, twisting both arguments by
`mhs.realSplittingMod` intertwines `cksParitySign` with `deligneParitySign` under `Q_ℂ`. -/
theorem IsPolarizedLimitingMHS.ratBilinFormToComplex_cksParitySign_realSplittingMod
    {w₀ : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
    {N : Module.End ℚ Vℚ} (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q (mhs.realSplittingMod x)
        (mhs.cksParitySign (mhs.realSplittingMod y)) =
      ratBilinFormToComplex hℚ hℂ Q x (mhs.deligneParitySign y) := by
  simp only [mhs.cksParitySign_eq_conj, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, mhs.realSplittingMod.symm_apply_apply,
    hL.ratBilinFormToComplex_realSplittingMod]

end CksRealSl2

/-! ### 3. Non-`ℝ`-split degenerating nodal curve witness (`τ = Complex.I`) -/

section NodalCurveWitness

private lemma nodalCurveMHS_I_e1_mem :
    ((1 : ℂ), (0 : ℂ)) ∈ (nodalCurveMHS Complex.I).deligneSplitting 0 0 := by
  rw [deligneSplitting_nodalCurveMHS_zero_zero]
  exact Submodule.subset_span (Set.mem_singleton _)

private lemma nodalCurveMHS_I_v1_mem :
    (Complex.I, (1 : ℂ)) ∈ (nodalCurveMHS Complex.I).deligneSplitting 1 1 := by
  rw [deligneSplitting_nodalCurveMHS_one_one]
  exact Submodule.subset_span (Set.mem_singleton _)

private lemma realSplittingUnipotent_nodalCurveMHS_I_e1 :
    (nodalCurveMHS Complex.I).realSplittingUnipotent (1, 0) = (1, 0) := by
  have he1 := nodalCurveMHS_I_e1_mem
  have hconj_e1 : latticeConj isBaseChange_nodalCurveComplexMap (1, 0) = (1, 0) := by simp
  rw [MixedHodgeStructure.realSplittingUnipotent_apply,
    (nodalCurveMHS Complex.I).swappedConj_of_mem he1, hconj_e1,
    (nodalCurveMHS Complex.I).deligneProj_of_mem he1, hconj_e1]

private lemma realSplittingUnipotent_nodalCurveMHS_I_v1 :
    (nodalCurveMHS Complex.I).realSplittingUnipotent (Complex.I, 1) = (-Complex.I, 1) := by
  have he1 := nodalCurveMHS_I_e1_mem
  have hv1 := nodalCurveMHS_I_v1_mem
  have hconj_v1 :
      latticeConj isBaseChange_nodalCurveComplexMap (Complex.I, 1) = (-Complex.I, 1) := by
    simp [Complex.conj_I]
  rw [MixedHodgeStructure.realSplittingUnipotent_apply,
    (nodalCurveMHS Complex.I).swappedConj_of_mem hv1, hconj_v1]
  have hdecomp : ((-Complex.I : ℂ), (1 : ℂ)) =
      (Complex.I, 1) + (-2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) := by
    ext <;> simp; ring
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, (nodalCurveMHS Complex.I).deligneProj_of_mem hv1,
    (nodalCurveMHS Complex.I).deligneProj_of_mem_ne (by decide) he1, smul_zero, add_zero, hconj_v1]

private lemma realSplittingUnipotent_sub_one_nodalCurveMHS_I_e1 :
    ((nodalCurveMHS Complex.I).realSplittingUnipotent - 1) (1, 0) = 0 := by
  rw [LinearMap.sub_apply, realSplittingUnipotent_nodalCurveMHS_I_e1, one_apply_eq_self, sub_self]

private lemma realSplittingUnipotent_sub_one_nodalCurveMHS_I_v1 :
    ((nodalCurveMHS Complex.I).realSplittingUnipotent - 1) (Complex.I, 1) =
      (-2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) := by
  rw [LinearMap.sub_apply, realSplittingUnipotent_nodalCurveMHS_I_v1, one_apply_eq_self]
  ext <;> simp; ring

private lemma realSplittingUnipotent_sub_one_sq_nodalCurveMHS_I :
    ((nodalCurveMHS Complex.I).realSplittingUnipotent - 1) ^ 2 = 0 := by
  refine (nodalCurveMHS Complex.I).ext_of_deligneSplitting fun p q x hx ↦ ?_
  by_cases h00 : (p, q) = (0, 0)
  · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
    rw [deligneSplitting_nodalCurveMHS_zero_zero, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rw [map_smul, sq, Module.End.mul_eq_comp, LinearMap.comp_apply,
      realSplittingUnipotent_sub_one_nodalCurveMHS_I_e1, map_zero, smul_zero, LinearMap.zero_apply]
  · by_cases h11 : (p, q) = (1, 1)
    · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      rw [deligneSplitting_nodalCurveMHS_one_one, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [map_smul, sq, Module.End.mul_eq_comp, LinearMap.comp_apply,
        realSplittingUnipotent_sub_one_nodalCurveMHS_I_v1, map_smul,
        realSplittingUnipotent_sub_one_nodalCurveMHS_I_e1, smul_zero, smul_zero,
        LinearMap.zero_apply]
    · have hx0 : x = 0 := (Submodule.mem_bot ℂ).1
        (deligneSplitting_nodalCurveMHS_eq_bot Complex.I h00 h11 ▸ hx)
      simp [hx0]

private lemma realSplittingLog_nodalCurveMHS_I_e1 :
    (nodalCurveMHS Complex.I).realSplittingLog (1, 0) = 0 := by
  rw [(nodalCurveMHS Complex.I).realSplittingLog_eq_sum
    realSplittingUnipotent_sub_one_sq_nodalCurveMHS_I]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.zero_add,
    Nat.cast_one, div_one, pow_one, one_smul, realSplittingUnipotent_sub_one_nodalCurveMHS_I_e1]

private lemma realSplittingLog_nodalCurveMHS_I_v1 :
    (nodalCurveMHS Complex.I).realSplittingLog (Complex.I, 1) = (-2 * Complex.I, 0) := by
  rw [(nodalCurveMHS Complex.I).realSplittingLog_eq_sum
    realSplittingUnipotent_sub_one_sq_nodalCurveMHS_I]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.zero_add,
    Nat.cast_one, div_one, pow_one, one_smul, realSplittingUnipotent_sub_one_nodalCurveMHS_I_v1]
  ext <;> simp

/-- Explicit evaluation `(nodalCurveMHS Complex.I).cksDelta (Complex.I, 1) = (-1, 0)`. -/
theorem cksDelta_nodalCurveMHS_I_apply :
    (nodalCurveMHS Complex.I).cksDelta (Complex.I, 1) = (-1, 0) := by
  rw [MixedHodgeStructure.cksDelta_def, LinearMap.smul_apply, realSplittingLog_nodalCurveMHS_I_v1]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    calc
      -(Complex.I / 2) * (-2 * Complex.I) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  · simp

/-- Non-triviality witness: `(nodalCurveMHS Complex.I).cksDelta ≠ 0`. -/
theorem cksDelta_nodalCurveMHS_I_ne_zero :
    (nodalCurveMHS Complex.I).cksDelta ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (Complex.I, 1)
  rw [cksDelta_nodalCurveMHS_I_apply, LinearMap.zero_apply] at h
  have h1 : (-1 : ℂ) = 0 := congrArg Prod.fst h
  norm_num at h1

/-- Non-trivial real `𝔰𝔩₂`-triple witness on `nodalCurvePolarizedLimitingMHS Complex.I`. -/
theorem isSl2Triple_nodalCurve_I :
    IsSl2Triple ((nodalCurveMHS Complex.I).cksGradingY 1)
      (isPolarizedLimitingMHS_nodalCurve Complex.I).cksRaisingN
      (rationalMapToComplex isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap
        isBaseChange_nodalCurveRatMap isBaseChange_nodalCurveComplexMap nodalCurveMonodromy :
        Module.End ℂ (ℂ × ℂ)) :=
  (isPolarizedLimitingMHS_nodalCurve Complex.I).isSl2Triple_cksGradingY_cksRaisingN
    nodalCurveMonodromy_ne_zero

private lemma realSplittingMod_nodalCurveMHS_I_v1 :
    (nodalCurveMHS Complex.I).realSplittingMod (Complex.I, 1) = (0, 1) := by
  have hlog_sq : (nodalCurveMHS Complex.I).realSplittingLog ^ 2 = 0 := by
    refine (nodalCurveMHS Complex.I).ext_of_deligneSplitting fun p q x hx ↦ ?_
    by_cases h00 : (p, q) = (0, 0)
    · rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
      rw [deligneSplitting_nodalCurveMHS_zero_zero, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [map_smul, sq, Module.End.mul_eq_comp, LinearMap.comp_apply,
        realSplittingLog_nodalCurveMHS_I_e1, map_zero, smul_zero, LinearMap.zero_apply]
    · by_cases h11 : (p, q) = (1, 1)
      · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
        rw [deligneSplitting_nodalCurveMHS_one_one, Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        rw [map_smul, sq, Module.End.mul_eq_comp, LinearMap.comp_apply,
          realSplittingLog_nodalCurveMHS_I_v1]
        have hvec : ((-2 * Complex.I : ℂ), (0 : ℂ)) = (-2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) := by
          ext <;> simp
        rw [hvec, map_smul, realSplittingLog_nodalCurveMHS_I_e1, smul_zero, smul_zero,
          LinearMap.zero_apply]
      · have hx0 : x = 0 := (Submodule.mem_bot ℂ).1
          (deligneSplitting_nodalCurveMHS_eq_bot Complex.I h00 h11 ▸ hx)
        simp [hx0]
  rw [MixedHodgeStructure.realSplittingMod_apply,
    (nodalCurveMHS Complex.I).realSplittingFlow_eq_sum hlog_sq (1 / 2 : ℂ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one, Nat.factorial_one,
    LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
    realSplittingLog_nodalCurveMHS_I_v1]
  ext <;> simp

/-- Explicit evaluation
`(nodalCurveMHS Complex.I).deligneParitySign (0, 1) = (-2 * Complex.I, -1)`. -/
theorem deligneParitySign_nodalCurveMHS_I_e2 :
    (nodalCurveMHS Complex.I).deligneParitySign (0, 1) = (-2 * Complex.I, -1) := by
  have hdecomp : ((0 : ℂ), (1 : ℂ)) =
      (-Complex.I) • ((1 : ℂ), (0 : ℂ)) + (Complex.I, (1 : ℂ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul,
    (nodalCurveMHS Complex.I).deligneParitySign_of_mem nodalCurveMHS_I_e1_mem,
    (nodalCurveMHS Complex.I).deligneParitySign_of_mem nodalCurveMHS_I_v1_mem]
  ext <;> simp; ring

/-- Explicit evaluation `(nodalCurveMHS Complex.I).cksParitySign (0, 1) = (0, -1)`. -/
theorem cksParitySign_nodalCurveMHS_I_e2 :
    (nodalCurveMHS Complex.I).cksParitySign (0, 1) = (0, -1) := by
  have he2_mem : ((0 : ℂ), (1 : ℂ)) ∈ (nodalCurveMHS Complex.I).realSplitting 1 1 := by
    rw [MixedHodgeStructure.realSplitting_def]
    exact ⟨(Complex.I, 1), nodalCurveMHS_I_v1_mem, realSplittingMod_nodalCurveMHS_I_v1⟩
  rw [(nodalCurveMHS Complex.I).cksParitySign_of_mem he2_mem]
  ext <;> simp

/-- **Concrete bilinear discrepancy between `deligneParitySign` and `cksParitySign`** on
`nodalCurvePolarizedLimitingMHS Complex.I`: at `x = y = (0, 1)`, `Q_ℂ(x, C̃ y) = 2 i ≠ 0` whereas
`Q_ℂ(x, C̃₁ y) = 0`. -/
theorem ratBilinFormToComplex_deligneParitySign_ne_cksParitySign_nodalCurve_I :
    let Qℂ := ratBilinFormToComplex isBaseChange_nodalCurveRatMap
      isBaseChange_nodalCurveComplexMap LinearMap.BilinForm.symplecticProd
    Qℂ (0, 1) ((nodalCurveMHS Complex.I).deligneParitySign (0, 1)) = 2 * Complex.I ∧
      Qℂ (0, 1) ((nodalCurveMHS Complex.I).cksParitySign (0, 1)) = 0 ∧
      Qℂ (0, 1) ((nodalCurveMHS Complex.I).deligneParitySign (0, 1)) ≠
        Qℂ (0, 1) ((nodalCurveMHS Complex.I).cksParitySign (0, 1)) := by
  dsimp only
  rw [deligneParitySign_nodalCurveMHS_I_e2, cksParitySign_nodalCurveMHS_I_e2,
    ratBilinFormToComplex_symplecticProd_apply, ratBilinFormToComplex_symplecticProd_apply]
  refine ⟨by ring, by ring, ?_⟩
  simp

/-- No nondegenerate untwisted complex bilinear form `B` on `ℂ × ℂ` can satisfy
`B x (deligneParitySign y) = B x (cksParitySign y)` for all `x, y` on `nodalCurveMHS Complex.I`. -/
theorem exists_bilinForm_deligneParitySign_ne_cksParitySign_nodalCurve_I
    (B : LinearMap.BilinForm ℂ (ℂ × ℂ)) (hB : B.Nondegenerate) :
    ∃ x y : ℂ × ℂ,
      B x ((nodalCurveMHS Complex.I).deligneParitySign y) ≠
        B x ((nodalCurveMHS Complex.I).cksParitySign y) := by
  by_contra! hall
  have hzero : (nodalCurveMHS Complex.I).deligneParitySign (0, 1) -
      (nodalCurveMHS Complex.I).cksParitySign (0, 1) = 0 := by
    refine hB.2 _ fun x ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact hall x (0, 1)
  rw [deligneParitySign_nodalCurveMHS_I_e2, cksParitySign_nodalCurveMHS_I_e2] at hzero
  have h1 : (-2 * Complex.I : ℂ) = 0 := by
    simpa using congrArg Prod.fst hzero
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h1

end NodalCurveWitness

end TauCeti.Hodge
