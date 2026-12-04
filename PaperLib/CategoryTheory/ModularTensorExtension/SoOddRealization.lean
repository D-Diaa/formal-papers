/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddEnvelope
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddWeyl
public import TauCeti.CategoryTheory.Semisimple.Rigid
import TauCeti.CategoryTheory.Simple.Endomorphism

/-!
# Categorical Modular Realization for Affine $\mathfrak{so}_{2r+1}$

This module constructs the bijection between the Kac--Peterson alcove `soOddAlcove r k` and the
simple isomorphism classes `TauCeti.SimpleClasses (SoOddModCat r k hr hk)` for every rank
$r \ge 2$ and positive integer level $k \ge 1$, verifies the Kac--Peterson unit, quantum
dimensions, ribbon twists, and Hopf links on the canonical representatives, and invokes
`soOddModularFusionRingOfRealization` to prove `affine_soOdd_wzw_modularity_proof`.

Main results:
1. Idempotent projectors `soOddIrredMor` and direct summand objects `soOddIrredObj` in
   `SoOddModCat r k hr hk`, with quantum dimension, ribbon twist, and Hopf link identities
   transported from `SoOddDecomp` via `SoOddEnvelope`.
2. Simplicity (`instSimpleSoOddIrredObj`), trivial-weight unit isomorphism
   (`nonempty_soOddIrredObj_iso_unit`), and weight orthogonality
   (`hom_soOddIrredObj_eq_zero_of_ne`).
3. Generation of all simple objects (`exists_iso_soOddIrredObj_of_simple`) via the regular
   alcove-plus-negligible decomposition `exists_soOddSpinorPow_alcove_decomp`.
4. Uniqueness per alcove weight (`nonempty_soOddIrredObj_iso_canObj`) via the central double
   braiding identity, normalized $S$-matrix orthogonality `soOddSMatrix_orthog`, and Frobenius
   reciprocity `TauCeti.exists_nonzero_to_tensor_rightDual_of_nonzero_from_simple`.
5. Main theorem `affine_soOdd_wzw_modularity_proof`.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory ExactPairing Idempotents TauCeti Limits
open PaperLib.CategoryTheory.ModularTensorExtension
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### 1. Irreducible Idempotent Objects and Invariants -/

section IrredObjects

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- The idempotent endomorphism in `SoOddCat r k hr hk` associated to a pole-free irreducible
projector `X : SoOddRegIrred r k n w`. -/
noncomputable def soOddIrredMor {n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    (SoOddCat.mk n : SoOddCat r k hr hk) ⟶ SoOddCat.mk n :=
  SoOddMor.ofReg X.projReg

@[simp]
lemma soOddIrredMor_hom {n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    (soOddIrredMor (hr := hr) (hk := hk) X).hom = X.projC := rfl

lemma soOddIrredMor_idem {n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    soOddIrredMor (hr := hr) (hk := hk) X ≫ soOddIrredMor (hr := hr) (hk := hk) X =
      soOddIrredMor (hr := hr) (hk := hk) X := by
  apply SoOddMor.ext
  rw [SoOddCat.comp_hom, soOddIrredMor_hom, X.projC_idem]

/-- The direct summand object in `SoOddModCat r k hr hk` cut out by a pole-free irreducible
projector `X : SoOddRegIrred r k n w`. -/
noncomputable def soOddIrredObj {n : ℕ} {w : Fin r → ℤ} (X : SoOddRegIrred r k n w) :
    SoOddModCat r k hr hk :=
  soOddObjOfIdem (soOddIrredMor (hr := hr) (hk := hk) X) (soOddIrredMor_idem X)

/-- Quantum dimension of `soOddIrredObj X` equals the Kac--Peterson quantum dimension
`soOddQDim r k w`. -/
theorem endAlgEquivOfSimple_quantumDim_soOddIrredObj {n : ℕ} {w : soOddAlcove r k}
    (X : SoOddRegIrred r k n w.1) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
      (End.of (TauCeti.quantumDim (soOddIrredObj (hr := hr) (hk := hk) X))) =
      (soOddQDim r k w : ℂ) :=
  (endAlgEquivOfSimple_quantumDim_objOfIdem _ _).trans (soOddRegIrred_qdimC hr hk w X)

/-- Ribbon twist on `soOddIrredObj X` acts by the Kac--Peterson twist scalar `soOddTwist r k w`. -/
theorem twist_hom_app_soOddIrredObj {n : ℕ} {w : soOddAlcove r k}
    (X : SoOddRegIrred r k n w.1) :
    TauCeti.BalancedCategory.twist.hom.app (soOddIrredObj (hr := hr) (hk := hk) X) =
      soOddTwist r k w • 𝟙 (soOddIrredObj (hr := hr) (hk := hk) X) :=
  twist_hom_app_objOfIdem _ _ (soOddTwist r k w) (soOddRegIrred_twistC hr w X)

/-- Hopf link between `soOddIrredObj X` and `soOddIrredObj Y` equals the normalized Kac--Peterson
$S$-matrix entry `soOddSMatrix r k w v`. -/
theorem endAlgEquivOfSimple_hopfLink_soOddIrredObj {a b : ℕ} {w v : soOddAlcove r k}
    (X : SoOddRegIrred r k a w.1) (Y : SoOddRegIrred r k b v.1) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
      (End.of (hopfLink (soOddIrredObj (hr := hr) (hk := hk) X)
        (soOddIrredObj (hr := hr) (hk := hk) Y))) =
      (soOddSMatrix r k w v : ℂ) :=
  (endAlgEquivOfSimple_hopfLink_objOfIdem _ _ _ _).trans
    (soOddRegIrred_hopfLinkC hr hk w v X Y)

/-- Every alcove pole-free irreducible projector cuts out a simple object of
`SoOddModCat r k hr hk`. -/
instance instSimpleSoOddIrredObj {n : ℕ} {w : soOddAlcove r k} (X : SoOddRegIrred r k n w.1) :
    Simple (soOddIrredObj (hr := hr) (hk := hk) X) := by
  let P := soOddIrredObj (hr := hr) (hk := hk) X
  have h1ne : 𝟙 P ≠ 0 := by
    intro h0
    have hqd0 : TauCeti.quantumDim P = 0 := by
      rw [← TauCeti.trace_id, h0, TauCeti.trace_zero]
    have hval := endAlgEquivOfSimple_quantumDim_soOddIrredObj (hr := hr) (hk := hk) X
    change TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
      (End.of (TauCeti.quantumDim P)) = (soOddQDim r k w : ℂ) at hval
    rw [hqd0] at hval
    have hz : End.of (0 : 𝟙_ (SoOddModCat r k hr hk) ⟶ 𝟙_ (SoOddModCat r k hr hk)) = 0 := rfl
    rw [hz, map_zero] at hval
    exact (Complex.ofReal_ne_zero.mpr (soOddQDim_pos hr hk w).ne') hval.symm
  have : Nontrivial (End P) := ⟨⟨1, 0, fun h ↦ h1ne (congrArg End.asHom h)⟩⟩
  let φ : ℂ →+* End P := algebraMap ℂ (End P)
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := soOddObjOfIdem_hom_lift f.asHom
    obtain ⟨g_reg, hgr⟩ := g.hasReg
    obtain ⟨z, hz⟩ := soOddRegIrred_schurC X g_reg
    have hpgp : soOddIrredMor (hr := hr) (hk := hk) X ≫ g ≫
        soOddIrredMor (hr := hr) (hk := hk) X =
        z • soOddIrredMor (hr := hr) (hk := hk) X := by
      apply SoOddMor.ext
      rw [SoOddCat.comp_hom, SoOddCat.comp_hom, SoOddQHom.comp_assoc, soOddIrredMor_hom,
        ← hgr, SoOddMor.smul_hom]
      exact hz
    refine ⟨z, End.ext (Karoubi.hom_ext_iff.mpr ?_)⟩
    change ((z • (1 : End P)).asHom).f = f.asHom.f
    rw [hg, hpgp, Functor.map_smul, Functor.map_smul]
    rfl
  exact simple_of_ringEquiv_end P (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩)

/-- Any pole-free irreducible projector of trivial weight `0 = (soOddUnit r k).1` yields an object
isomorphic to the monoidal unit `𝟙_ (SoOddModCat r k hr hk)`. -/
theorem nonempty_soOddIrredObj_iso_unit {n : ℕ} (X : SoOddRegIrred r k n (soOddUnit r k).1) :
    Nonempty (soOddIrredObj (hr := hr) (hk := hk) X ≅ 𝟙_ (SoOddModCat r k hr hk)) := by
  obtain ⟨f_reg, g_reg, hgf, hfg⟩ := soOddRegIrred_split_zero X
  let f : (SoOddCat.mk 0 : SoOddCat r k hr hk) ⟶ SoOddCat.mk n := SoOddMor.ofReg f_reg
  let g : (SoOddCat.mk n : SoOddCat r k hr hk) ⟶ SoOddCat.mk 0 := SoOddMor.ofReg g_reg
  have hfg_cat : f ≫ g = 𝟙 (SoOddCat.mk 0 : SoOddCat r k hr hk) := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, SoOddMor.ofReg_hom, SoOddMor.ofReg_hom, ← soOddEvRoot_comp, hgf,
      soOddEvRoot_id, SoOddCat.id_hom]
  have hgf_cat : g ≫ f = soOddIrredMor (hr := hr) (hk := hk) X := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, SoOddMor.ofReg_hom, SoOddMor.ofReg_hom, ← soOddEvRoot_comp, hfg,
      soOddIrredMor_hom, SoOddRegIrred.projC_def]
  have hpg : soOddIrredMor (hr := hr) (hk := hk) X ≫ g = g := by
    rw [← hgf_cat, Category.assoc, hfg_cat, Category.comp_id]
  have hfp : f ≫ soOddIrredMor (hr := hr) (hk := hk) X = f := by
    rw [← hgf_cat, ← Category.assoc, hfg_cat, Category.id_comp]
  let Qfun := PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))
  let emb := Mat_.embedding (SoOddCat r k hr hk)
  let iso0 : soOddIrredObj (hr := hr) (hk := hk) X ≅
      (soOddToModCat r k hr hk).obj (SoOddCat.mk 0) :=
    { hom := ⟨Qfun.map (emb.map g), by
        change Qfun.map (emb.map (soOddIrredMor (hr := hr) (hk := hk) X)) ≫
            Qfun.map (emb.map g) ≫ 𝟙 _ = Qfun.map (emb.map g)
        rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, hpg]⟩
      inv := ⟨Qfun.map (emb.map f), by
        change 𝟙 _ ≫ Qfun.map (emb.map f) ≫
            Qfun.map (emb.map (soOddIrredMor (hr := hr) (hk := hk) X)) = Qfun.map (emb.map f)
        rw [Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, hfp]⟩
      hom_inv_id := Karoubi.hom_ext_iff.mpr (by
        change Qfun.map (emb.map g) ≫ Qfun.map (emb.map f) =
          Qfun.map (emb.map (soOddIrredMor (hr := hr) (hk := hk) X))
        rw [← Functor.map_comp, ← Functor.map_comp, hgf_cat])
      inv_hom_id := Karoubi.hom_ext_iff.mpr (by
        change Qfun.map (emb.map f) ≫ Qfun.map (emb.map g) = 𝟙 _
        rw [← Functor.map_comp, ← Functor.map_comp, hfg_cat, Functor.map_id, Functor.map_id]) }
  let isoU : (soOddToModCat r k hr hk).obj (SoOddCat.mk 0) ≅ 𝟙_ (SoOddModCat r k hr hk) :=
    (Qfun ⋙ Idempotents.toKaroubi
      (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))).mapIso
      (Mat_.embeddingUnitIso (C := SoOddCat r k hr hk)).symm
  exact ⟨iso0 ≪≫ isoU⟩

/-- Distinct highest weights have only the zero morphism between their associated objects in
`SoOddModCat r k hr hk`. -/
theorem hom_soOddIrredObj_eq_zero_of_ne {a b : ℕ} {w₁ w₂ : Fin r → ℤ} (hne : w₁ ≠ w₂)
    (X : SoOddRegIrred r k a w₁) (Y : SoOddRegIrred r k b w₂)
    (f : soOddIrredObj (hr := hr) (hk := hk) X ⟶ soOddIrredObj (hr := hr) (hk := hk) Y) :
    f = 0 := by
  obtain ⟨g, hg⟩ := soOddObjOfIdem_hom_lift f
  obtain ⟨g_reg, hgr⟩ := g.hasReg
  have h0 : soOddIrredMor (hr := hr) (hk := hk) X ≫ g ≫
      soOddIrredMor (hr := hr) (hk := hk) Y = 0 := by
    apply SoOddMor.ext
    rw [SoOddCat.comp_hom, SoOddCat.comp_hom, SoOddQHom.comp_assoc, soOddIrredMor_hom,
      soOddIrredMor_hom, ← hgr, SoOddMor.zero_hom]
    exact soOddRegIrred_homC_eq_zero_of_ne hne X Y g_reg
  apply Karoubi.hom_ext_iff.mpr
  rw [hg, h0, Functor.map_zero, Functor.map_zero]
  rfl

end IrredObjects

/-- Canonical pole-free irreducible projector chosen for each alcove weight `w`. -/
noncomputable def soOddCanProj {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    SoOddRegIrred r k (w.1 ⟨0, by omega⟩).toNat w.1 :=
  Classical.choice (exists_soOddRegIrred_alcove hr hk w)

/-- Canonical simple object in `SoOddModCat r k hr hk` representing each alcove weight `w`. -/
noncomputable abbrev soOddCanObj {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    SoOddModCat r k hr hk :=
  soOddIrredObj (hr := hr) (hk := hk) (soOddCanProj hr hk w)

/-! ### 2. Generation of All Simple Objects -/

section Generation

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Every simple object of `SoOddModCat r k hr hk` is isomorphic to `soOddIrredObj X` for some
alcove weight `w` and pole-free irreducible projector `X`. -/
theorem exists_iso_soOddIrredObj_of_simple (S : SoOddModCat r k hr hk) [Simple S] :
    ∃ (w : soOddAlcove r k) (n : ℕ) (X : SoOddRegIrred r k n w.1),
      Nonempty (S ≅ soOddIrredObj (hr := hr) (hk := hk) X) := by
  classical
  let Qfun := PaperLib.CategoryTheory.toNumericalQuotient (Mat_ (SoOddCat r k hr hk))
  let Kfun := Idempotents.toKaroubi
    (PaperLib.CategoryTheory.NumericalQuotient (Mat_ (SoOddCat r k hr hk)))
  let M : Mat_ (SoOddCat r k hr hk) := S.X.as
  let proj : ∀ i : M.ι, M ⟶ (Mat_.embedding (SoOddCat r k hr hk)).obj (M.X i) := fun i j _ ↦
    if h : j = i then eqToHom (by subst h; rfl) else 0
  let incl : ∀ i : M.ι, (Mat_.embedding (SoOddCat r k hr hk)).obj (M.X i) ⟶ M := fun i _ l ↦
    if h : i = l then eqToHom (by subst h; rfl) else 0
  have hpartM : (∑ i : M.ι, proj i ≫ incl i) = 𝟙 M := by
    ext j l
    have hsum : (∑ i : M.ι, proj i ≫ incl i) j l = ∑ i : M.ι, (proj i ≫ incl i) j l :=
      map_sum (AddMonoidHom.mk' (fun f : M ⟶ M ↦ f j l) fun _ _ ↦ rfl) _ _
    rw [hsum]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)).trans ?_
    · rw [Mat_.comp_apply, Fintype.sum_unique]
      change (if h : j = i then eqToHom _ else 0) ≫ incl i PUnit.unit l = 0
      split_ifs with h
      · exact (hij h.symm).elim
      · exact zero_comp
    · rw [Mat_.comp_apply, Fintype.sum_unique]
      by_cases hjl : j = l
      · subst hjl
        change (if h : j = j then eqToHom _ else 0) ≫
            (if h : j = j then eqToHom _ else 0) = (𝟙 M) j j
        rw [Mat_.id_apply_self]
        simp
      · change (if h : j = j then eqToHom _ else 0) ≫
            (if h : j = l then eqToHom _ else 0) = (𝟙 M) j l
        rw [Mat_.id_apply_of_ne M j l hjl]
        simp [hjl]
  have hpartS : (∑ i : M.ι,
      (Karoubi.decompId_i S ≫ Kfun.map (Qfun.map (proj i))) ≫
        (Kfun.map (Qfun.map (incl i)) ≫ Karoubi.decompId_p S)) = 𝟙 S := by
    have hKQ : (∑ i : M.ι, Kfun.map (Qfun.map (proj i)) ≫ Kfun.map (Qfun.map (incl i))) =
        𝟙 (Kfun.obj S.X) := by
      have h1 : (∑ i : M.ι, (Qfun ⋙ Kfun).map (proj i ≫ incl i)) =
          (Qfun ⋙ Kfun).map (∑ i : M.ι, proj i ≫ incl i) :=
        (map_sum (Qfun ⋙ Kfun).mapAddHom _ _).symm
      rw [hpartM, Functor.map_id] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Kfun.map (Qfun.map (proj i)) ≫ Kfun.map (Qfun.map (incl i)) =
        Kfun.map (Qfun.map (proj i ≫ incl i))
      rw [← Functor.map_comp, ← Functor.map_comp]
    calc
      ∑ i : M.ι, (Karoubi.decompId_i S ≫ Kfun.map (Qfun.map (proj i))) ≫
          (Kfun.map (Qfun.map (incl i)) ≫ Karoubi.decompId_p S)
        = ∑ i : M.ι, Karoubi.decompId_i S ≫
            (Kfun.map (Qfun.map (proj i)) ≫ Kfun.map (Qfun.map (incl i))) ≫
            Karoubi.decompId_p S := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp only [Category.assoc]
      _ = Karoubi.decompId_i S ≫ (∑ i : M.ι, Kfun.map (Qfun.map (proj i)) ≫
            Kfun.map (Qfun.map (incl i))) ≫ Karoubi.decompId_p S := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = Karoubi.decompId_i S ≫ 𝟙 (Kfun.obj S.X) ≫ Karoubi.decompId_p S := by rw [hKQ]
      _ = 𝟙 S := by
          apply Karoubi.hom_ext_iff.mpr
          change S.p ≫ (𝟙 S.X ≫ S.p) = S.p
          rw [Category.id_comp, S.idem]
  have hex_i : ∃ i : M.ι,
      (Karoubi.decompId_i S ≫ Kfun.map (Qfun.map (proj i))) ≫
        (Kfun.map (Qfun.map (incl i)) ≫ Karoubi.decompId_p S) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : 𝟙 S = 0 := hpartS.symm.trans (Finset.sum_eq_zero fun i _ ↦ h i)
    exact CategoryTheory.id_ne_zero S h0
  obtain ⟨i, hi_ne⟩ := hex_i
  let a : SoOddCat r k hr hk := M.X i
  let u : S ⟶ (soOddToModCat r k hr hk).obj a :=
    Karoubi.decompId_i S ≫ Kfun.map (Qfun.map (proj i))
  let v : (soOddToModCat r k hr hk).obj a ⟶ S :=
    Kfun.map (Qfun.map (incl i)) ≫ Karoubi.decompId_p S
  obtain ⟨m, w, X, R_reg, _, hsum_mat, hR_tr⟩ := exists_soOddSpinorPow_alcove_decomp hr hk a.len
  have hpartA : (∑ j : Fin m, soOddIrredMor (hr := hr) (hk := hk) (X j)) +
      SoOddMor.ofReg R_reg = 𝟙 a := by
    apply SoOddMor.ext; apply SoOddQHom.ext; apply Matrix.ext; intro y x
    have hmat_sum : (∑ j : Fin m, soOddIrredMor (hr := hr) (hk := hk) (X j)).hom.toMatrix =
        ∑ j : Fin m, (X j).projC.toMatrix :=
      map_sum (AddMonoidHom.mk' (fun f : a ⟶ a ↦ f.hom.toMatrix) fun _ _ ↦ rfl) _ _
    have hadd : ((∑ j : Fin m, soOddIrredMor (hr := hr) (hk := hk) (X j)) +
        SoOddMor.ofReg R_reg).hom.toMatrix y x =
        (∑ j : Fin m, (X j).projC.toMatrix y x) + (soOddEvRoot R_reg).toMatrix y x := by
      rw [SoOddMor.add_hom, SoOddQHom.add_toMatrix, hmat_sum, Matrix.add_apply,
        Matrix.sum_apply, SoOddMor.ofReg_hom]
    rw [hadd, SoOddCat.id_hom, SoOddQHom.id_toMatrix]
    have hev := congrArg (fun M ↦ soOddEvAt (soOddRootVal r k) (M y x)) hsum_mat
    rw [Matrix.add_apply, map_add, Matrix.sum_apply, map_sum] at hev
    have h1 : soOddEvAt (soOddRootVal r k) ((1 : Matrix _ _ _) y x) =
        (1 : Matrix _ _ ℂ) y x := by
      by_cases hyx : y = x
      · subst hyx; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hyx, map_zero]
    rw [h1] at hev
    exact hev
  have hR_zero : (soOddToModCat r k hr hk).map (SoOddMor.ofReg R_reg : a ⟶ a) = 0 := by
    apply soOddToModCat_map_eq_zero_of_trace_zero
    intro g
    obtain ⟨g_reg, hgr⟩ := g.hasReg
    rw [SoOddMor.ofReg_hom, ← hgr]
    exact hR_tr g_reg
  have hsum_uv : (∑ j : Fin m,
      (u ≫ Karoubi.decompId_p (soOddIrredObj (hr := hr) (hk := hk) (X j))) ≫
        (Karoubi.decompId_i (soOddIrredObj (hr := hr) (hk := hk) (X j)) ≫ v)) = u ≫ v := by
    let addHom : AddMonoidHom (a ⟶ a)
        ((soOddToModCat r k hr hk).obj a ⟶ (soOddToModCat r k hr hk).obj a) :=
      AddMonoidHom.mk' (fun f ↦ (soOddToModCat r k hr hk).map f) fun f g ↦ by
        change (Mat_.embedding (SoOddCat r k hr hk) ⋙ Qfun ⋙ Kfun).map (f + g) =
          (Mat_.embedding (SoOddCat r k hr hk) ⋙ Qfun ⋙ Kfun).map f +
            (Mat_.embedding (SoOddCat r k hr hk) ⋙ Qfun ⋙ Kfun).map g
        exact Functor.map_add (Mat_.embedding (SoOddCat r k hr hk) ⋙ Qfun ⋙ Kfun)
    have hF : (∑ j : Fin m,
        (soOddToModCat r k hr hk).map (soOddIrredMor (hr := hr) (hk := hk) (X j))) =
        𝟙 ((soOddToModCat r k hr hk).obj a) := by
      have h1 := congrArg addHom hpartA
      have hid : addHom (𝟙 a) = 𝟙 ((soOddToModCat r k hr hk).obj a) :=
        Functor.map_id (soOddToModCat r k hr hk) a
      rw [map_add, map_sum, hid] at h1
      change (∑ j : Fin m, (soOddToModCat r k hr hk).map
        (soOddIrredMor (hr := hr) (hk := hk) (X j))) +
        (soOddToModCat r k hr hk).map (SoOddMor.ofReg R_reg) = _ at h1
      rw [hR_zero, add_zero] at h1
      exact h1
    calc
      ∑ j : Fin m, (u ≫ Karoubi.decompId_p (soOddIrredObj (hr := hr) (hk := hk) (X j))) ≫
          (Karoubi.decompId_i (soOddIrredObj (hr := hr) (hk := hk) (X j)) ≫ v)
        = ∑ j : Fin m, u ≫
            ((soOddToModCat r k hr hk).map (soOddIrredMor (hr := hr) (hk := hk) (X j))) ≫ v := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          apply Karoubi.hom_ext_iff.mpr
          let uf : S.X ⟶ (soOddIrredObj (hr := hr) (hk := hk) (X j)).X := u.f
          let vf : (soOddIrredObj (hr := hr) (hk := hk) (X j)).X ⟶ S.X := v.f
          let pj : (soOddIrredObj (hr := hr) (hk := hk) (X j)).X ⟶
              (soOddIrredObj (hr := hr) (hk := hk) (X j)).X :=
            (soOddIrredObj (hr := hr) (hk := hk) (X j)).p
          have hp : pj ≫ pj = pj := (soOddIrredObj (hr := hr) (hk := hk) (X j)).idem
          change (uf ≫ pj) ≫ (pj ≫ vf) = uf ≫ (pj ≫ vf)
          rw [Category.assoc uf pj (pj ≫ vf), ← Category.assoc pj pj vf, hp]
      _ = u ≫ (∑ j : Fin m,
            (soOddToModCat r k hr hk).map (soOddIrredMor (hr := hr) (hk := hk) (X j))) ≫ v := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = u ≫ v := by rw [hF, Category.id_comp]
  have hex_j : ∃ j : Fin m,
      u ≫ Karoubi.decompId_p (soOddIrredObj (hr := hr) (hk := hk) (X j)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : u ≫ v = 0 := hsum_uv.symm.trans (Finset.sum_eq_zero fun j _ ↦ by
      rw [h j, zero_comp])
    exact hi_ne h0
  obtain ⟨j, hj_ne⟩ := hex_j
  have : IsIso (u ≫ Karoubi.decompId_p (soOddIrredObj (hr := hr) (hk := hk) (X j))) :=
    isIso_of_hom_simple hj_ne
  exact ⟨w j, a.len, X j,
    ⟨asIso (u ≫ Karoubi.decompId_p (soOddIrredObj (hr := hr) (hk := hk) (X j)))⟩⟩

end Generation

/-! ### 3. Uniqueness per Alcove Weight via Central Double Braiding -/

section Uniqueness

private noncomputable def doubleBraidCentral {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] (X Y : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
    ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
    X ◁ @ExactPairing.evaluation C _ _ Yᘁ Y (TauCeti.pivotalExactPairing Y) ≫ (ρ_ X).hom

private lemma trace_doubleBraidCentral {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] (X Y : C) :
    TauCeti.trace (doubleBraidCentral X Y) = hopfLink X Y := by
  unfold doubleBraidCentral
  rw [hopfLink_def, TauCeti.trace_eq_rightTrace, TauCeti.trace_eq_rightTrace,
    ← TauCeti.rightTrace_tensorObj]

private lemma doubleBraidCentral_tensor {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] (X Y Z : C) :
    doubleBraidCentral X (Y ⊗ Z) = doubleBraidCentral X Z ≫ doubleBraidCentral X Y := by
  have h1 : doubleBraidCentral X (Y ⊗ Z) =
      (ρ_ X).inv ≫
        X ◁ (@ExactPairing.coevaluation C _ _ (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)
          (@ExactPairing.tensor C _ _ Y Z Yᘁ Zᘁ _ _)) ≫
        (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).inv ≫
        ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) ≫
        (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom ≫
        X ◁ (@ExactPairing.evaluation C _ _ (Zᘁ ⊗ Yᘁ) (Y ⊗ Z)
          (@ExactPairing.tensor C _ _ Zᘁ Yᘁ Z Y (TauCeti.pivotalExactPairing Z)
            (TauCeti.pivotalExactPairing Y))) ≫
        (ρ_ X).hom := by
    simp only [doubleBraidCentral, TauCeti.pivotalExactPairing_tensor_evaluation]
    rw [← TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom Y Z]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hslide :
        (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
          (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).hom ≫
          X ◁ (Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom =
        X ◁ (Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
          (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).inv ≫
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) ≫
          (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by
      have hex :
          ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
            (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom =
          (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
            ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ) :=
        (whisker_exchange ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom)
          (rightDualTensorIso Y Z).hom).symm
      calc
        _ = (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
              (((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Y ⊗ Z)ᘁ ≫
                (X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom) ≫
              (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by monoidal
        _ = (α_ X (Y ⊗ Z) (Y ⊗ Z)ᘁ).inv ≫
              ((X ⊗ Y ⊗ Z) ◁ (rightDualTensorIso Y Z).hom ≫
                ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ▷ (Zᘁ ⊗ Yᘁ)) ≫
              (α_ X (Y ⊗ Z) (Zᘁ ⊗ Yᘁ)).hom := by rw [hex]
        _ = _ := by monoidal
    rw [reassoc_of% hslide]
  rw [h1, ExactPairing.tensor_coevaluation,
    @ExactPairing.tensor_evaluation C _ _ _ _ _ _ (TauCeti.pivotalExactPairing Z)
      (TauCeti.pivotalExactPairing Y)]
  have hbraid :
      (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫
        (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom := by
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hbraid]
  have hnat : (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z =
      doubleBraidCentral X Z ▷ Y ≫ (β_ X Y).hom :=
    (braiding_naturality_left (doubleBraidCentral X Z) Y).symm
  have hinner :
      (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
        ((β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom) ▷ Yᘁ ≫
        (α_ X Y Yᘁ).hom ≫
        X ◁ @ExactPairing.evaluation C _ _ Yᘁ Y (TauCeti.pivotalExactPairing Y) ≫ (ρ_ X).hom =
      doubleBraidCentral X Z ≫ doubleBraidCentral X Y := by
    rw [← Category.assoc (β_ X Y).hom, hnat, Category.assoc, comp_whiskerRight, Category.assoc,
      ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    rfl
  have hmid :
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η_ Z Zᘁ ≫ (α_ (X ⊗ Y) Z Zᘁ).inv ≫
        ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫
          (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z) ▷ Zᘁ ≫ (α_ (X ⊗ Y) Z Zᘁ).hom ≫
        (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
        (ρ_ (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom := by
    have hL : (X ⊗ Y) ◁ η_ Z Zᘁ ≫ (β_ X Y).hom ▷ (Z ⊗ Zᘁ) =
        (β_ X Y).hom ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ η_ Z Zᘁ :=
      whisker_exchange (β_ X Y).hom (η_ Z Zᘁ)
    have hR : (β_ Y X).hom ▷ (Z ⊗ Zᘁ) ≫
        (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) =
        (Y ⊗ X) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
        (β_ Y X).hom ▷ 𝟙_ C :=
      (whisker_exchange (β_ Y X).hom
        (@ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z))).symm
    calc
      _ = (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ η_ Z Zᘁ ≫ (β_ X Y).hom ▷ (Z ⊗ Zᘁ)) ⊗≫
            Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Zᘁ ⊗≫
            ((β_ Y X).hom ▷ (Z ⊗ Zᘁ) ≫
              (X ⊗ Y) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z)) ≫
            (ρ_ (X ⊗ Y)).hom := by monoidal
      _ = (ρ_ (X ⊗ Y)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ η_ Z Zᘁ) ⊗≫
            Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Zᘁ ⊗≫
            ((Y ⊗ X) ◁ @ExactPairing.evaluation C _ _ Zᘁ Z (TauCeti.pivotalExactPairing Z) ≫
              (β_ Y X).hom ▷ 𝟙_ C) ≫ (ρ_ (X ⊗ Y)).hom := by rw [hL, hR]
      _ = (β_ X Y).hom ≫ Y ◁ doubleBraidCentral X Z ≫ (β_ Y X).hom := by
            simp only [doubleBraidCentral]; monoidal
  rw [← hinner, ← hmid]
  monoidal

private lemma hopfLink_biproduct {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] {ι : Type*} [Fintype ι] (X : C) (f : ι → C) [HasBiproduct f] :
    hopfLink X (⨁ f) = ∑ i : ι, hopfLink X (f i) := by
  simp only [hopfLink_def, TauCeti.trace_eq_rightTrace]
  have hid : 𝟙 (X ⊗ ⨁ f) = ∑ i : ι, (X ◁ biproduct.π f i) ≫ (X ◁ biproduct.ι f i) := by
    rw [← MonoidalCategory.whiskerLeft_id, ← biproduct.total, whiskerLeft_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MonoidalCategory.whiskerLeft_comp]
  calc
    TauCeti.rightTrace ((β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom)
        = TauCeti.rightTrace (𝟙 (X ⊗ ⨁ f) ≫ (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom) := by
            rw [Category.id_comp]
    _ = ∑ i : ι, TauCeti.rightTrace
          (((X ◁ biproduct.π f i) ≫ (X ◁ biproduct.ι f i)) ≫
            (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom) := by
          rw [hid, Preadditive.sum_comp, TauCeti.rightTrace_sum]
    _ = ∑ i : ι, TauCeti.rightTrace ((β_ X (f i)).hom ≫ (β_ (f i) X).hom) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Category.assoc, TauCeti.rightTrace_comm, Category.assoc, Category.assoc]
          have hnat :
              (X ◁ biproduct.ι f i) ≫ (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom ≫
                (X ◁ biproduct.π f i) =
              (β_ X (f i)).hom ≫ (β_ (f i) X).hom ≫
                (X ◁ (biproduct.ι f i ≫ biproduct.π f i)) := by
            rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc,
              ← MonoidalCategory.whiskerLeft_comp]
          rw [hnat, biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.comp_id]

private lemma twist_hom_conj {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [TauCeti.BalancedCategory C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ TauCeti.BalancedCategory.twist.hom.app Y ≫ e.inv =
      TauCeti.BalancedCategory.twist.hom.app X := by
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.hom
  dsimp only [Functor.id_map, Functor.id_obj] at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

private lemma nonempty_soOddIrredObj_iso_rightDual {a b : ℕ} {w : soOddAlcove r k}
    (P : SoOddRegIrred r k a w.1) (Q : SoOddRegIrred r k b w.1) :
    Nonempty (soOddIrredObj (hr := hr) (hk := hk) P ≅
      (soOddIrredObj (hr := hr) (hk := hk) Q)ᘁ) := by
  classical
  obtain ⟨ι, hι, f, hf_simple, hbf, ⟨iso⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples
      (soOddIrredObj (hr := hr) (hk := hk) P ⊗ soOddIrredObj (hr := hr) (hk := hk) Q)
  let _ := hι; let _ := hf_simple; let _ := hbf
  choose u n Y he using fun α : ι ↦ exists_iso_soOddIrredObj_of_simple (hr := hr) (hk := hk) (f α)
  have hpoint (v : soOddAlcove r k) :
      (soOddSMatrix r k w v : ℂ) * (soOddSMatrix r k w v : ℂ) =
        ∑ α : ι, (soOddSMatrix r k (soOddUnit r k) v : ℂ) *
          (soOddSMatrix r k (u α) v : ℂ) := by
    have hscalar {m : ℕ} (Z : SoOddRegIrred r k m w.1) :
        let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ (soOddCanObj hr hk v)
          (End.of (doubleBraidCentral (soOddCanObj hr hk v)
            (soOddIrredObj (hr := hr) (hk := hk) Z)))
        c * (soOddQDim r k v : ℂ) = (soOddSMatrix r k v w : ℂ) := by
      intro c
      have hc_id : doubleBraidCentral (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) Z) = c • 𝟙 (soOddCanObj hr hk v) :=
        (TauCeti.endAlgEquivOfSimple_smul_id
          (End.of (doubleBraidCentral (soOddCanObj hr hk v)
            (soOddIrredObj (hr := hr) (hk := hk) Z)))).symm
      have htr : TauCeti.trace (doubleBraidCentral (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) Z)) =
          c • TauCeti.quantumDim (soOddCanObj hr hk v) := by
        rw [hc_id, TauCeti.trace_smul, TauCeti.trace_id]
      rw [trace_doubleBraidCentral] at htr
      have htrC := congrArg
        (fun g ↦ TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk)) (End.of g)) htr
      have hhl := endAlgEquivOfSimple_hopfLink_soOddIrredObj (hr := hr) (hk := hk)
        (soOddCanProj hr hk v) Z
      have hqd := endAlgEquivOfSimple_quantumDim_soOddIrredObj (hr := hr) (hk := hk)
        (soOddCanProj hr hk v)
      rw [hhl, End.of_smul, map_smul, smul_eq_mul, hqd] at htrC
      exact htrC.symm
    let cp : ℂ := TauCeti.endAlgEquivOfSimple ℂ (soOddCanObj hr hk v)
      (End.of (doubleBraidCentral (soOddCanObj hr hk v) (soOddIrredObj (hr := hr) (hk := hk) P)))
    let cq : ℂ := TauCeti.endAlgEquivOfSimple ℂ (soOddCanObj hr hk v)
      (End.of (doubleBraidCentral (soOddCanObj hr hk v) (soOddIrredObj (hr := hr) (hk := hk) Q)))
    have hcp_id : doubleBraidCentral (soOddCanObj hr hk v)
        (soOddIrredObj (hr := hr) (hk := hk) P) = cp • 𝟙 (soOddCanObj hr hk v) :=
      (TauCeti.endAlgEquivOfSimple_smul_id
        (End.of (doubleBraidCentral (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) P)))).symm
    have hcq_id : doubleBraidCentral (soOddCanObj hr hk v)
        (soOddIrredObj (hr := hr) (hk := hk) Q) = cq • 𝟙 (soOddCanObj hr hk v) :=
      (TauCeti.endAlgEquivOfSimple_smul_id
        (End.of (doubleBraidCentral (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) Q)))).symm
    have hLHS : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
        (End.of (hopfLink (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) P ⊗ soOddIrredObj (hr := hr) (hk := hk) Q))) =
        cq * cp * (soOddQDim r k v : ℂ) := by
      have hqd := endAlgEquivOfSimple_quantumDim_soOddIrredObj (hr := hr) (hk := hk)
        (soOddCanProj hr hk v)
      rw [← trace_doubleBraidCentral, doubleBraidCentral_tensor, hcq_id, hcp_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
        TauCeti.trace_smul, TauCeti.trace_id, End.of_smul, map_smul, smul_eq_mul, hqd]
    have hRHS : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (SoOddModCat r k hr hk))
        (End.of (hopfLink (soOddCanObj hr hk v)
          (soOddIrredObj (hr := hr) (hk := hk) P ⊗ soOddIrredObj (hr := hr) (hk := hk) Q))) =
        ∑ α : ι, (soOddSMatrix r k v (u α) : ℂ) := by
      rw [hopfLink_eq_of_iso (Iso.refl _) iso, hopfLink_biproduct]
      have hEndSum : End.of (∑ α : ι, hopfLink (soOddCanObj hr hk v) (f α)) =
          ∑ α : ι, End.of (hopfLink (soOddCanObj hr hk v) (f α)) :=
        map_sum (AddMonoidHom.mk'
          (fun g : 𝟙_ (SoOddModCat r k hr hk) ⟶ 𝟙_ (SoOddModCat r k hr hk) ↦ End.of g)
          fun _ _ ↦ rfl) _ _
      rw [hEndSum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      obtain ⟨eα⟩ := he α
      rw [hopfLink_eq_of_iso (Iso.refl _) eα]
      exact endAlgEquivOfSimple_hopfLink_soOddIrredObj (hr := hr) (hk := hk)
        (soOddCanProj hr hk v) (Y α)
    have hprod := congrArg ((soOddQDim r k v : ℂ) * ·) (hLHS.symm.trans hRHS)
    calc
      (soOddSMatrix r k w v : ℂ) * (soOddSMatrix r k w v : ℂ)
        = (soOddSMatrix r k v w : ℂ) * (soOddSMatrix r k v w : ℂ) := by
          rw [soOddSMatrix_symm]
      _ = (cq * (soOddQDim r k v : ℂ)) * (cp * (soOddQDim r k v : ℂ)) := by
          rw [hscalar Q, hscalar P]
      _ = (soOddQDim r k v : ℂ) * (cq * cp * (soOddQDim r k v : ℂ)) := by ring
      _ = (soOddQDim r k v : ℂ) * ∑ α : ι, (soOddSMatrix r k v (u α) : ℂ) := hprod
      _ = ∑ α : ι, (soOddQDim r k v : ℂ) * (soOddSMatrix r k v (u α) : ℂ) := Finset.mul_sum ..
      _ = ∑ α : ι, (soOddSMatrix r k (soOddUnit r k) v : ℂ) *
            (soOddSMatrix r k (u α) v : ℂ) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [soOddSMatrix_unit_left, soOddSMatrix_symm r k v (u α)]
  have hsum_all := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hpoint v
  have hL : ∑ v : soOddAlcove r k, (soOddSMatrix r k w v : ℂ) * (soOddSMatrix r k w v : ℂ) =
      ((∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 : ℝ) : ℂ) := by
    have h := congrArg Complex.ofReal (soOddSMatrix_orthog hr hk w w)
    simp only [↓reduceIte, Complex.ofReal_sum, Complex.ofReal_mul] at h
    exact h.trans (Complex.ofReal_sum _ _).symm
  have hR : ∑ v : soOddAlcove r k,
        (∑ α : ι, (soOddSMatrix r k (soOddUnit r k) v : ℂ) *
          (soOddSMatrix r k (u α) v : ℂ)) =
      ∑ α : ι, if soOddUnit r k = u α then
        ((∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h := congrArg Complex.ofReal (soOddSMatrix_orthog hr hk (soOddUnit r k) (u α))
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
    rw [h]
    split_ifs <;> simp
  rw [hL, hR] at hsum_all
  have hD_pos : 0 < ∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 :=
    Finset.sum_pos (fun y _ ↦ sq_pos_of_pos (soOddQDim_pos hr hk y))
      ⟨soOddUnit r k, Finset.mem_univ _⟩
  have hD_ne : ((∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hex_α : ∃ α : ι, soOddUnit r k = u α := by
    by_contra hall
    push Not at hall
    have h0 : ∑ α : ι, (if soOddUnit r k = u α then
        ((∑ y : soOddAlcove r k, soOddQDim r k y ^ 2 : ℝ) : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ ite_eq_right_iff.mpr fun heq ↦ (hall α heq).elim
    exact hD_ne (hsum_all.trans h0)
  obtain ⟨α₀, hα₀⟩ := hex_α
  obtain ⟨eα₀⟩ := he α₀
  have hY0 : Nonempty (soOddIrredObj (hr := hr) (hk := hk) (Y α₀) ≅
      𝟙_ (SoOddModCat r k hr hk)) := by
    have aux : ∀ (u0 : soOddAlcove r k) (_ : soOddUnit r k = u0)
        (Y0 : SoOddRegIrred r k (n α₀) u0.1),
        Nonempty (soOddIrredObj (hr := hr) (hk := hk) Y0 ≅ 𝟙_ (SoOddModCat r k hr hk)) := by
      rintro _ rfl Y0
      exact nonempty_soOddIrredObj_iso_unit (hr := hr) (hk := hk) Y0
    exact aux (u α₀) hα₀ (Y α₀)
  obtain ⟨eU⟩ := hY0
  let hiso0 : 𝟙_ (SoOddModCat r k hr hk) ≅ f α₀ := eU.symm ≪≫ eα₀.symm
  let g : 𝟙_ (SoOddModCat r k hr hk) ⟶
      soOddIrredObj (hr := hr) (hk := hk) P ⊗ soOddIrredObj (hr := hr) (hk := hk) Q :=
    hiso0.hom ≫ biproduct.ι f α₀ ≫ iso.inv
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h1 : g ≫ iso.hom ≫ biproduct.π f α₀ ≫ hiso0.inv = 𝟙 (𝟙_ (SoOddModCat r k hr hk)) := by
      simp only [g, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc,
        Iso.hom_inv_id]
    rw [hg0, zero_comp] at h1
    exact CategoryTheory.id_ne_zero (𝟙_ (SoOddModCat r k hr hk)) h1.symm
  obtain ⟨h, hh_ne⟩ :=
    TauCeti.exists_nonzero_to_tensor_rightDual_of_nonzero_from_simple
      (U := 𝟙_ (SoOddModCat r k hr hk)) hg_ne
  let h' : soOddIrredObj (hr := hr) (hk := hk) P ⟶ (soOddIrredObj (hr := hr) (hk := hk) Q)ᘁ :=
    h ≫ (λ_ (soOddIrredObj (hr := hr) (hk := hk) Q)ᘁ).hom
  have hh'_ne : h' ≠ 0 := by
    intro h0
    apply hh_ne
    have := congrArg (· ≫ (λ_ (soOddIrredObj (hr := hr) (hk := hk) Q)ᘁ).inv) h0
    simpa only [h', Category.assoc, Iso.hom_inv_id, Category.comp_id, zero_comp] using this
  have : IsIso h' := isIso_of_hom_simple hh'_ne
  exact ⟨asIso h'⟩

/-- Any two pole-free irreducible projectors of the same alcove weight `w` yield isomorphic simple
objects in `SoOddModCat r k hr hk`. -/
theorem nonempty_soOddIrredObj_iso_canObj {n : ℕ} {w : soOddAlcove r k}
    (X : SoOddRegIrred r k n w.1) :
    Nonempty (soOddIrredObj (hr := hr) (hk := hk) X ≅ soOddCanObj hr hk w) := by
  obtain ⟨e₁⟩ := nonempty_soOddIrredObj_iso_rightDual (hr := hr) (hk := hk) X
    (soOddCanProj hr hk w)
  obtain ⟨e₂⟩ := nonempty_soOddIrredObj_iso_rightDual (hr := hr) (hk := hk)
    (soOddCanProj hr hk w) (soOddCanProj hr hk w)
  exact ⟨e₁ ≪≫ e₂.symm⟩

end Uniqueness

/-! ### 4. Equivalence of Simple Classes and Modular Realization Proof -/

section ModularRealization

/-- Equivalence between `soOddAlcove r k` and `TauCeti.SimpleClasses (SoOddModCat r k hr hk)`. -/
noncomputable def soOddAlcoveEquivSimpleClasses (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    soOddAlcove r k ≃ TauCeti.SimpleClasses (SoOddModCat r k hr hk) :=
  Equiv.ofBijective (fun w ↦ TauCeti.SimpleClasses.classOf (soOddCanObj hr hk w)) <| by
    constructor
    · intro w₁ w₂ h
      by_contra hne
      have hne_wt : w₁.1 ≠ w₂.1 := fun heq ↦ hne (Subtype.ext heq)
      obtain ⟨e⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h
      have h0 : e.hom = 0 :=
        hom_soOddIrredObj_eq_zero_of_ne (hr := hr) (hk := hk) hne_wt
          (soOddCanProj hr hk w₁) (soOddCanProj hr hk w₂) e.hom
      have hid : 𝟙 (soOddCanObj hr hk w₁) = 0 := by
        calc 𝟙 _ = e.hom ≫ e.inv := e.hom_inv_id.symm
          _ = 0 := by rw [h0, zero_comp]
      exact CategoryTheory.id_ne_zero (soOddCanObj hr hk w₁) hid
    · intro C
      obtain ⟨w, n, X, ⟨eX⟩⟩ := exists_iso_soOddIrredObj_of_simple (hr := hr) (hk := hk) C.repr
      obtain ⟨eCan⟩ := nonempty_soOddIrredObj_iso_canObj (hr := hr) (hk := hk) X
      refine ⟨w, ?_⟩
      rw [← TauCeti.SimpleClasses.classOf_repr C]
      exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
        ⟨(eX ≪≫ eCan).symm⟩

/-- **Affine $\mathfrak{so}_{2r+1}$ WZW Modularity** proof via the numerical quotient and Karoubi
envelope `SoOddModCat r k hr hk`. -/
theorem affine_soOdd_wzw_modularity_proof (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ M : ModularFusionRing (soOddAlcove r k),
      IsSoOddKacPetersonRing r k hr (Equiv.refl _) M ∧ ExistsModularRealization M := by
  have hrepr (w : soOddAlcove r k) :
      Nonempty (((soOddAlcoveEquivSimpleClasses r k hr hk) w).repr ≅ soOddCanObj hr hk w) :=
    ⟨TauCeti.SimpleClasses.classOfReprIso (soOddCanObj hr hk w)⟩
  refine soOddModularFusionRingOfRealization hr hk (SoOddModCat r k hr hk)
    (soOddAlcoveEquivSimpleClasses r k hr hk) ?_ ?_ ?_ ?_
  · obtain ⟨eU⟩ := nonempty_soOddIrredObj_iso_unit (hr := hr) (hk := hk)
      (soOddCanProj hr hk (soOddUnit r k))
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨eU⟩
  · intro i
    obtain ⟨ei⟩ := hrepr i
    rw [TauCeti.quantumDim_congr ei]
    exact endAlgEquivOfSimple_quantumDim_soOddIrredObj (hr := hr) (hk := hk)
      (soOddCanProj hr hk i)
  · intro i
    obtain ⟨ei⟩ := hrepr i
    rw [← twist_hom_conj ei,
      twist_hom_app_soOddIrredObj (hr := hr) (hk := hk) (soOddCanProj hr hk i),
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  · intro i j
    obtain ⟨ei⟩ := hrepr i
    obtain ⟨ej⟩ := hrepr j
    rw [hopfLink_eq_of_iso ei ej]
    exact endAlgEquivOfSimple_hopfLink_soOddIrredObj (hr := hr) (hk := hk)
      (soOddCanProj hr hk i) (soOddCanProj hr hk j)

end ModularRealization

end CategoryTheory
