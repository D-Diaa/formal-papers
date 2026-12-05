module

public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import PaperLib.RepresentationTheory.PadicGL.AntiDiagSymplectic
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic Grassmannian Orbits, Closed Identity Orbits, and Mirabolic Factorization

Witt-extension transitivity for `PadicGL.antiDiagSymplectic` and `PadicGL.symplecticMirabolic`,
closedness of the identity double cosets `P_{l,2n+1-l} · Sp_{2n}` in `GL_{2n+1}` and
`P_{n,n} · P(Sp_{2n})` in `GL_{2n}`, the symplectic Grassmannian orbit classification
`GL_{2n} = ⨆_{a ≤ k/2} P_{k,2n-k} w_{k,a} Sp_{2n}`, and the last-column unipotent shear
factorization of the mirabolic subgroup `Q_{m+1}`.

## Main declarations

* `PadicGL.stdSpan`, `PadicGL.stdSpan_def`, `PadicGL.mem_stdSpan_iff`, `PadicGL.finrank_stdSpan`.
* `PadicGL.IsTotallyIsotropicAntiDiagSymplectic`,
  `PadicGL.exists_antiDiagSymplectic_extend`, `PadicGL.exists_antiDiagSymplectic_map_stdSpan_eq`,
  `PadicGL.exists_symplecticMirabolic_map_stdSpan_eq`.
* `PadicGL.twoBlockParabolicFin`, `PadicGL.mem_twoBlockParabolicFin_iff_map_stdSpan`,
  `PadicGL.mem_twoBlockParabolic_mul_antiDiagSymplecticOdd_iff`,
  `PadicGL.isClosed_twoBlockParabolic_mul_antiDiagSymplecticOdd`,
  `PadicGL.isClosed_quotient_twoBlockParabolic_mul_antiDiagSymplecticOdd`,
  `PadicGL.mem_twoBlockParabolic_mul_symplecticMirabolic_iff`,
  `PadicGL.isClosed_twoBlockParabolic_mul_symplecticMirabolic`,
  `PadicGL.isClosed_quotient_twoBlockParabolic_mul_symplecticMirabolic`.
* `PadicGL.permUnit`, `PadicGL.grassmannPerm`, `PadicGL.grassmannRep`,
  `PadicGL.grassmannModelSubspace`, `PadicGL.wittGrassmannOrbit_decomp`,
  `PadicGL.unipotentLastCol`, `PadicGL.unipotentLastCol_mul_embedUpperLeft`,
  `PadicGL.mirabolicSubgroup_factor`.
-/

@[expose] public section

open Matrix Finset Module
open scoped Pointwise

namespace PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Standard coordinate spans and Witt transitivity -/

section Helpers
variable {F : Type*} [Field F]
private def linEquivToGL {N : ℕ} (Φ : (Fin N → F) ≃ₗ[F] (Fin N → F)) : GL (Fin N) F :=
  { val := LinearMap.toMatrix' Φ.toLinearMap, inv := LinearMap.toMatrix' Φ.symm.toLinearMap
    val_inv := by rw [← LinearMap.toMatrix'_comp, show Φ.toLinearMap.comp Φ.symm.toLinearMap =
      LinearMap.id from LinearMap.ext Φ.apply_symm_apply, LinearMap.toMatrix'_id]
    inv_val := by rw [← LinearMap.toMatrix'_comp, show Φ.symm.toLinearMap.comp Φ.toLinearMap =
      LinearMap.id from LinearMap.ext Φ.symm_apply_apply, LinearMap.toMatrix'_id] }

private lemma linEquivToGL_mulVec {N : ℕ} (Φ : (Fin N → F) ≃ₗ[F] (Fin N → F)) (v : Fin N → F) :
    (linEquivToGL Φ).val.mulVec v = Φ v := by
  change (LinearMap.toMatrix' Φ.toLinearMap).mulVec v = Φ v
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

private def glToLinEquiv {N : ℕ} (g : GL (Fin N) F) : (Fin N → F) ≃ₗ[F] (Fin N → F) :=
  { toLinearMap := Matrix.toLin' g.val, invFun := Matrix.toLin' g.inv
    left_inv := fun v ↦ by
      change g.inv *ᵥ (g.val *ᵥ v) = v; rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
    right_inv := fun v ↦ by
      change g.val *ᵥ (g.inv *ᵥ v) = v; rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec] }

/-- Applying an invertible matrix `g : GL (Fin N) F` preserves submodule dimension. -/
lemma glToLinEquiv_finrank_map {N : ℕ} (g : GL (Fin N) F) (S : Submodule F (Fin N → F)) :
    finrank F (S.map (Matrix.toLin' g.val)) = finrank F S :=
  LinearEquiv.finrank_map_eq (glToLinEquiv g) S

/-- Composition law for `Submodule.map` along `Matrix.toLin'` on `GL (Fin N) F`. -/
lemma map_toLin'_mul {N : ℕ} (a b : GL (Fin N) F) (S : Submodule F (Fin N → F)) :
    (S.map (Matrix.toLin' b.val)).map (Matrix.toLin' a.val) = S.map (Matrix.toLin' (a * b).val) :=
  by rw [← Submodule.map_comp, Units.val_mul, Matrix.toLin'_mul]

/-- Every element of `PadicGL.antiDiagSymplectic` preserves `PadicGL.symplecticBilinForm`. -/
lemma symplecticBilinForm_mulVec_of_mem {n : ℕ} {h : GL (Fin (2 * n)) F}
    (hh : h ∈ antiDiagSymplectic F n) (u v : Fin (2 * n) → F) :
    symplecticBilinForm F n (h.val.mulVec u) (h.val.mulVec v) = symplecticBilinForm F n u v := by
  rw [symplecticBilinForm_apply, symplecticBilinForm_apply, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    (mem_antiDiagSymplectic_iff F).mp hh, Matrix.dotProduct_mulVec]

private lemma map_subtype_comp_eq {N : ℕ} {U W : Submodule F (Fin N → F)} {h : GL (Fin N) F}
    (e : U ≃ₗ[F] W) (hheq : ∀ x : U, h.val.mulVec x.1 = (e x).1) :
    U.map (Matrix.toLin' h.val) = W := by
  ext w; simp only [Submodule.mem_map, Matrix.toLin'_apply]
  exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ (hheq ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).2,
    fun hw ↦ ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, by simpa using hheq (e.symm ⟨w, hw⟩)⟩⟩

private lemma finrank_compl_eq {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] {SU CU : Submodule F V}
    {SW CW : Submodule F W} (hCU : IsCompl SU CU) (hCW : IsCompl SW CW)
    (hv : finrank F V = finrank F W) (hs : finrank F SU = finrank F SW) :
    finrank F CU = finrank F CW := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq SU CU
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq SW CW
  rw [hCU.sup_eq_top, hCU.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
  rw [hCW.sup_eq_top, hCW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2; omega

/-- Any two equal-dimensional subspaces of a finite-dimensional vector space are related by a
linear automorphism of the ambient space. -/
lemma exists_gl_map_subspace_eq {N : ℕ} (U W : Submodule F (Fin N → F))
    (hdim : finrank F U = finrank F W) :
    ∃ g : GL (Fin N) F, U.map (Matrix.toLin' g.val) = W := by
  obtain ⟨CU, hCU⟩ := U.exists_isCompl; obtain ⟨CW, hCW⟩ := W.exists_isCompl
  let eU := LinearEquiv.ofFinrankEq U W hdim
  let Φ : (Fin N → F) ≃ₗ[F] (Fin N → F) := (U.prodEquivOfIsCompl CU hCU).symm.trans
    ((LinearEquiv.prodCongr eU
      (LinearEquiv.ofFinrankEq CU CW (finrank_compl_eq hCU hCW rfl hdim))).trans
      (W.prodEquivOfIsCompl CW hCW))
  have hΦ_apply : ∀ x : U, Φ x.1 = (eU x).1 := fun x ↦ by
    have h1 : (U.prodEquivOfIsCompl CU hCU).symm x.1 = (x, 0) :=
      (U.prodEquivOfIsCompl CU hCU).injective (by
        rw [LinearEquiv.apply_symm_apply]; change x.1 = x.1 + 0; simp)
    simp [Φ, h1]
  have hΦ : U.map Φ.toLinearMap = W := by
    ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ (hΦ_apply ⟨u, hu⟩).symm ▸ (eU ⟨u, hu⟩).2,
      fun hw ↦ ⟨(eU.symm ⟨w, hw⟩).1, (eU.symm ⟨w, hw⟩).2, by rw [hΦ_apply]; simp⟩⟩
  refine ⟨linEquivToGL Φ, ?_⟩
  rw [← hΦ]; congr 1; exact LinearMap.ext (linEquivToGL_mulVec Φ)

private lemma exists_linearEquiv_map_vec {U W : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (hdim : finrank F U = finrank F W) {u : U} {w : W} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ e : U ≃ₗ[F] W, e u = w := by
  obtain ⟨CU, hCU⟩ := (F ∙ u).exists_isCompl; obtain ⟨CW, hCW⟩ := (F ∙ w).exists_isCompl
  have hdu : finrank F (F ∙ u) = finrank F (F ∙ w) := by
    rw [finrank_span_singleton hu, finrank_span_singleton hw]
  have hC := finrank_compl_eq hCU hCW hdim hdu
  let eL : (F ∙ u) ≃ₗ[F] (F ∙ w) := (LinearEquiv.toSpanNonzeroSingleton F U u hu).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton F W w hw)
  have h1 : ((F ∙ u).prodEquivOfIsCompl CU hCU).symm u =
      (⟨u, Submodule.mem_span_singleton_self u⟩, 0) :=
    ((F ∙ u).prodEquivOfIsCompl CU hCU).injective (by
      rw [LinearEquiv.apply_symm_apply]; change u = u + 0; simp)
  have hu1 : (LinearEquiv.toSpanNonzeroSingleton F U u hu).symm
      ⟨u, Submodule.mem_span_singleton_self u⟩ = 1 :=
    (LinearEquiv.toSpanNonzeroSingleton F U u hu).injective <| Subtype.ext (by simp)
  have hL : eL ⟨u, Submodule.mem_span_singleton_self u⟩ =
      ⟨w, Submodule.mem_span_singleton_self w⟩ := by
    dsimp only [eL, LinearEquiv.trans_apply]; rw [hu1]; ext; simp
  refine ⟨((F ∙ u).prodEquivOfIsCompl CU hCU).symm.trans ((LinearEquiv.prodCongr eL
    (LinearEquiv.ofFinrankEq CU CW hC)).trans ((F ∙ w).prodEquivOfIsCompl CW hCW)), ?_⟩
  change ((F ∙ w).prodEquivOfIsCompl CW hCW)
    ((LinearEquiv.prodCongr eL _) (((F ∙ u).prodEquivOfIsCompl CU hCU).symm u)) = w
  rw [h1]; simp [hL]
end Helpers

section StdSpan
variable (F : Type*) [Field F]
/-- The standard coordinate subspace $E_d = \mathrm{span}_F\{e_i : i < d\} \subseteq F^N$. -/
def stdSpan {N : ℕ} (d : ℕ) : Submodule F (Fin N → F) :=
  Submodule.span F {v : Fin N → F | ∃ i : Fin N, i.1 < d ∧ v = Pi.single i 1}

/-- Defining formula for `PadicGL.stdSpan`. -/
lemma stdSpan_def {N : ℕ} (d : ℕ) :
    stdSpan F (N := N) d =
      Submodule.span F {v : Fin N → F | ∃ i : Fin N, i.1 < d ∧ v = Pi.single i 1} := rfl

/-- A vector $v \in F^N$ lies in `stdSpan F d` iff all coordinates at indices $\ge d$ vanish. -/
@[simp, grind =] lemma mem_stdSpan_iff {N d : ℕ} {v : Fin N → F} :
    v ∈ stdSpan F (N := N) d ↔ ∀ i : Fin N, d ≤ i.1 → v i = 0 := by
  refine ⟨fun hv ↦ Submodule.span_induction (fun _ ⟨j, hj, hve⟩ i hi ↦ hve ▸
    Pi.single_eq_of_ne (fun h ↦ by subst h; omega) 1) (fun _ _ ↦ rfl)
    (fun _ _ _ _ hx hy i hi ↦ by simp [hx i hi, hy i hi])
    (fun _ _ _ hx i hi ↦ by simp [hx i hi]) hv, fun hv ↦ ?_⟩
  have hdecomp : v = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < d),
      v i • Pi.single i (1 : F) := by
    ext j; rw [Finset.sum_apply]
    by_cases hj : j.1 < d
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h)]; simp
    · rw [hv j (not_lt.mp hj)]; symm; exact Finset.sum_eq_zero fun i hi ↦ by
        simp [show j ≠ i from fun h ↦ hj (h ▸ (Finset.mem_filter.mp hi).2)]
  rw [hdecomp]; exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)

/-- When $d \le N$, the standard subspace `stdSpan F d` has dimension $d$. -/
@[simp] theorem finrank_stdSpan {N d : ℕ} (hd : d ≤ N) :
    finrank F (stdSpan F (N := N) d) = d := by
  refine (LinearEquiv.finrank_eq (R := F) (M := Fin d → F) ?_).symm.trans (finrank_fin_fun F)
  exact { toFun := fun c ↦ ⟨fun i ↦ if hi : i.1 < d then c ⟨i.1, hi⟩ else 0,
            (mem_stdSpan_iff F).mpr fun i hi ↦ by simp [not_lt.mpr hi]⟩
          invFun := fun v j ↦ v.1 ⟨j.1, lt_of_lt_of_le j.2 hd⟩
          map_add' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp
          map_smul' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp
          left_inv := fun _ ↦ funext fun j ↦ by simp [j.2]
          right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
            by_cases hi : i.1 < d
            · simp [hi]
            · simp [hi, (mem_stdSpan_iff F).mp v.2 i (not_lt.mp hi)] }

/-- Subspace $W \subseteq F^{2n}$ is totally isotropic for `symplecticBilinForm F n`. -/
def IsTotallyIsotropicAntiDiagSymplectic {n : ℕ} (W : Submodule F (Fin (2 * n) → F)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, symplecticBilinForm F n u v = 0

/-- Defining characterization of `PadicGL.IsTotallyIsotropicAntiDiagSymplectic`. -/
@[simp, grind =] lemma isTotallyIsotropic_antiDiagSymplectic_iff {n : ℕ}
    (W : Submodule F (Fin (2 * n) → F)) :
    IsTotallyIsotropicAntiDiagSymplectic F W ↔
      ∀ u ∈ W, ∀ v ∈ W, symplecticBilinForm F n u v = 0 := Iff.rfl

/-- For $l \le n$, `stdSpan F l` in $F^{2n}$ is totally isotropic for `symplecticBilinForm F n`. -/
theorem isTotallyIsotropic_antiDiagSymplectic_stdSpan {n l : ℕ} (hl : l ≤ n) :
    IsTotallyIsotropicAntiDiagSymplectic F (stdSpan F (N := 2 * n) l) := by
  intro u hu v hv; rw [symplecticBilinForm_apply, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, antiDiagJ_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : l ≤ j.1
  · rw [(mem_stdSpan_iff F).mp hv j hj, mul_zero]
  · rw [Finset.sum_eq_zero (fun i _ ↦ by
      by_cases hi : l ≤ i.1
      · rw [(mem_stdSpan_iff F).mp hu i hi, zero_mul]
      · by_cases hin : i.1 < n <;> simp [hin, show i.1 + j.1 ≠ 2 * n - 1 by omega]), zero_mul]

/-- Witt's extension theorem for `antiDiagSymplectic F n`. -/
theorem exists_antiDiagSymplectic_extend {n : ℕ} {S : Submodule F (Fin (2 * n) → F)}
    (f : S →ₗ[F] (Fin (2 * n) → F)) (hf : Function.Injective f)
    (hfB : ∀ x y : S, symplecticBilinForm F n (f x) (f y) = symplecticBilinForm F n x y) :
    ∃ h ∈ antiDiagSymplectic F n, ∀ x : S, h.val.mulVec x.1 = f x := by
  obtain ⟨Φ, hΦ⟩ := (symplecticBilinForm_isAlt F n).exists_isometryGroup_extend
    (symplecticBilinForm_nondegenerate F n) f hf hfB
  let h := linEquivToGL Φ.1
  refine ⟨h, (mem_antiDiagSymplectic_iff F).mpr <| Matrix.ext fun i j ↦ ?_,
    fun x ↦ (linEquivToGL_mulVec Φ.1 x.1).trans (hΦ x)⟩
  have hiso := (LinearMap.BilinForm.mem_isometryGroup_iff.mp Φ.2) (Pi.single i 1) (Pi.single j 1)
  rw [symplecticBilinForm_apply, symplecticBilinForm_apply,
    ← linEquivToGL_mulVec Φ.1, ← linEquivToGL_mulVec Φ.1] at hiso
  have hlhs : (h.val.mulVec (Pi.single i 1)) ⬝ᵥ (antiDiagJ F n).mulVec
      (h.val.mulVec (Pi.single j 1)) = (h.valᵀ * antiDiagJ F n * h.val) i j := by
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, Matrix.single_vecMul, one_smul, dotProduct_single, mul_one,
      ← Matrix.mul_assoc]; rfl
  have hrhs : (Pi.single i (1 : F)) ⬝ᵥ (antiDiagJ F n).mulVec (Pi.single j 1) =
      antiDiagJ F n i j := by rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
  exact hlhs.symm.trans (hiso.trans hrhs)

/-- Witt transitivity on $l$-dimensional totally isotropic subspaces ($l \le n$). -/
theorem exists_antiDiagSymplectic_map_stdSpan_eq {n l : ℕ} (hl : l ≤ n)
    {W : Submodule F (Fin (2 * n) → F)} (hdim : finrank F W = l)
    (hiso : IsTotallyIsotropicAntiDiagSymplectic F W) :
    ∃ h ∈ antiDiagSymplectic F n, (stdSpan F (N := 2 * n) l).map (Matrix.toLin' h.val) = W := by
  let e := LinearEquiv.ofFinrankEq (stdSpan F (N := 2 * n) l) W
    ((finrank_stdSpan F (by omega)).trans hdim.symm)
  obtain ⟨h, hh, hheq⟩ := exists_antiDiagSymplectic_extend F (W.subtype.comp e.toLinearMap)
    (W.injective_subtype.comp e.injective) fun x y ↦ (hiso (e x).1 (e x).2 (e y).1 (e y).2).trans
      (isTotallyIsotropic_antiDiagSymplectic_stdSpan F hl x.1 x.2 y.1 y.2).symm
  exact ⟨h, hh, map_subtype_comp_eq e hheq⟩

/-- Witt transitivity for `symplecticMirabolic F n` on Lagrangian subspaces containing $e_1$. -/
theorem exists_symplecticMirabolic_map_stdSpan_eq {n : ℕ} (hn : 1 ≤ n)
    {W : Submodule F (Fin (2 * n) → F)} (hdim : finrank F W = n)
    (hiso : IsTotallyIsotropicAntiDiagSymplectic F W)
    (he1 : Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (1 : F) ∈ W) :
    ∃ h ∈ symplecticMirabolic F n, (stdSpan F (N := 2 * n) n).map (Matrix.toLin' h.val) = W := by
  let e1 : Fin (2 * n) → F := Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (1 : F)
  let uE : stdSpan F (N := 2 * n) n := ⟨e1, (mem_stdSpan_iff F).mpr fun i hi ↦
    Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1⟩
  let uW : W := ⟨e1, he1⟩
  have huE : uE ≠ 0 := fun h ↦ by
    simpa [uE, e1] using congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
  have huW : uW ≠ 0 := fun h ↦ by
    simpa [uW, e1] using congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
  obtain ⟨e, he_uE⟩ := exists_linearEquiv_map_vec
    ((finrank_stdSpan F (by omega)).trans hdim.symm) huE huW
  obtain ⟨h, hh, hheq⟩ := exists_antiDiagSymplectic_extend F (W.subtype.comp e.toLinearMap)
    (W.injective_subtype.comp e.injective) fun x y ↦ (hiso (e x).1 (e x).2 (e y).1 (e y).2).trans
      (isTotallyIsotropic_antiDiagSymplectic_stdSpan F le_rfl x.1 x.2 y.1 y.2).symm
  exact ⟨h, ⟨hh, fun _ ↦ by
    have h0 := hheq uE; change h.val.mulVec e1 = (e uE).1 at h0; rw [he_uE] at h0; exact h0⟩,
    map_subtype_comp_eq e hheq⟩
end StdSpan

/-! ### Section 2: Reindexed two-block parabolics and closed identity orbits -/

section ClosedIdentityOrbits
/-- The two-block parabolic $P_{a, N-a}$ reindexed into $\mathrm{GL}_N(R)$ for $a \le N$. -/
def twoBlockParabolicFin (R : Type*) [CommRing R] {N : ℕ} (a : ℕ) (ha : a ≤ N) :
    Subgroup (GL (Fin N) R) :=
  (twoBlockParabolic R a (N - a)).map
    (Equiv.reindexGL (finCongr (Nat.add_sub_of_le ha)) R).toMonoidHom

/-- Defining formula for `PadicGL.twoBlockParabolicFin`. -/
lemma twoBlockParabolicFin_def (R : Type*) [CommRing R] {N : ℕ} (a : ℕ) (ha : a ≤ N) :
    twoBlockParabolicFin R a ha = (twoBlockParabolic R a (N - a)).map
      (Equiv.reindexGL (finCongr (Nat.add_sub_of_le ha)) R).toMonoidHom := rfl

@[simp, grind =] lemma mem_twoBlockParabolicFin_iff {F : Type*} [Field F] {N a : ℕ} (ha : a ≤ N)
    {g : GL (Fin N) F} :
    g ∈ twoBlockParabolicFin F a ha ↔ ∀ i j : Fin N, a ≤ i.1 → j.1 < a → g.val i j = 0 := by
  let e := finCongr (Nat.add_sub_of_le ha); let eGL := Equiv.reindexGL e F
  simp only [twoBlockParabolicFin, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    mem_twoBlockParabolic_iff_of_field]
  exact ⟨fun ⟨p, hp, hpe⟩ i j hi hj ↦ hpe ▸ by
      simpa [eGL, Equiv.coe_reindexGL, Matrix.submatrix_apply, e] using
        hp (e.symm i) (e.symm j) (by simpa [e] using hi) (by simpa [e] using hj),
    fun hg ↦ ⟨eGL.symm g, fun i j hi hj ↦ by
      simpa [eGL, Equiv.coe_reindexGL, Matrix.submatrix_apply, e] using
        hg (e i) (e j) (by simpa [e] using hi) (by simpa [e] using hj), eGL.apply_symm_apply g⟩⟩

/-- Over a field $F$, $g \in \mathrm{twoBlockParabolicFin}\, F\, a\, ha$ iff $g$ stabilizes
`stdSpan F a`. -/
theorem mem_twoBlockParabolicFin_iff_map_stdSpan {F : Type*} [Field F] {N a : ℕ} (ha : a ≤ N)
    (g : GL (Fin N) F) :
    g ∈ twoBlockParabolicFin F a ha ↔
      (stdSpan F (N := N) a).map (Matrix.toLin' g.val) = stdSpan F (N := N) a := by
  rw [mem_twoBlockParabolicFin_iff]
  refine ⟨fun hg ↦ Submodule.eq_of_le_of_finrank_eq ?_ (glToLinEquiv_finrank_map g _),
    fun heq i j hi hj ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; rw [mem_stdSpan_iff]; intro i hi
    change (g.val.mulVec v) i = 0; rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k.1 < a
      · rw [hg i k hi hk, zero_mul]
      · rw [(mem_stdSpan_iff F).mp hv k (not_lt.mp hk), mul_zero]
  · have hej : Pi.single j (1 : F) ∈ stdSpan F (N := N) a := (mem_stdSpan_iff F).mpr fun k hk ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; omega) 1
    have h0 := (mem_stdSpan_iff F).mp (heq ▸ Submodule.mem_map_of_mem hej) i hi
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one] at h0; exact h0

/-- Grassmannian criterion for membership in `twoBlockParabolicFin F a ha * H`. -/
lemma mem_twoBlockParabolicFin_mul_iff {F : Type*} [Field F] {N a : ℕ} (ha : a ≤ N)
    (H : Subgroup (GL (Fin N) F)) (g : GL (Fin N) F) :
    g ∈ (twoBlockParabolicFin F a ha : Set (GL (Fin N) F)) * (H : Set (GL (Fin N) F)) ↔
      ∃ h ∈ H, (stdSpan F (N := N) a).map (Matrix.toLin' g.inv) =
        (stdSpan F (N := N) a).map (Matrix.toLin' h.val) := by
  simp only [Set.mem_mul, SetLike.mem_coe]
  refine ⟨fun ⟨p, hp, h, hh, hge⟩ ↦ ⟨h⁻¹, Subgroup.inv_mem _ hh, hge ▸ by
      have hp' := (mem_twoBlockParabolicFin_iff_map_stdSpan ha p⁻¹).mp (Subgroup.inv_mem _ hp)
      change (stdSpan F (N := N) a).map (Matrix.toLin' (p * h)⁻¹.val) =
        (stdSpan F (N := N) a).map (Matrix.toLin' h⁻¹.val)
      rw [_root_.mul_inv_rev, ← map_toLin'_mul, hp']⟩,
    fun ⟨h, hh, heq⟩ ↦ ⟨g * h, ?_, h⁻¹, Subgroup.inv_mem _ hh, by simp⟩⟩
  rw [mem_twoBlockParabolicFin_iff_map_stdSpan, ← map_toLin'_mul, ← heq]
  change ((stdSpan F (N := N) a).map (Matrix.toLin' g⁻¹.val)).map (Matrix.toLin' g.val) = _
  rw [map_toLin'_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id]

private lemma isTotallyIsotropic_range_iff {F : Type*} [Field F] {n l : ℕ}
    (B : Matrix (Fin (2 * n)) (Fin l) F) :
    IsTotallyIsotropicAntiDiagSymplectic F (LinearMap.range (Matrix.toLin' B)) ↔
      Bᵀ * antiDiagJ F n * B = 0 := by
  constructor
  · intro hiso; ext j₁ j₂
    have h := hiso (B.mulVec (Pi.single j₁ 1)) ⟨Pi.single j₁ 1, rfl⟩
      (B.mulVec (Pi.single j₂ 1)) ⟨Pi.single j₂ 1, rfl⟩
    rw [symplecticBilinForm_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact (show (Bᵀ * antiDiagJ F n * B) j₁ j₂ = _ by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl).trans h
  · rintro hB _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change symplecticBilinForm F n (B.mulVec x) (B.mulVec y) = 0
    rw [symplecticBilinForm_apply, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hB, Matrix.vecMul_zero,
      zero_dotProduct]

private lemma range_firstCols {F : Type*} [Field F] {M N l : ℕ} (hl : l ≤ N)
    (A : Matrix (Fin M) (Fin N) F) :
    LinearMap.range (Matrix.toLin' (Matrix.of fun i (j : Fin l) ↦ A i ⟨j.1, by omega⟩)) =
      (stdSpan F (N := N) l).map (Matrix.toLin' A) := by
  let e : (Fin l → F) →ₗ[F] (Fin N → F) :=
    { toFun := fun c i ↦ if hi : i.1 < l then c ⟨i.1, hi⟩ else 0
      map_add' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }
  have he_range : LinearMap.range e = stdSpan F (N := N) l := by
    ext v; simp only [LinearMap.mem_range, mem_stdSpan_iff]
    exact ⟨fun ⟨c, hce⟩ i hi ↦ hce ▸ by simp [e, not_lt.mpr hi],
      fun hv ↦ ⟨fun j ↦ v ⟨j.1, by omega⟩, funext fun i ↦ by
        by_cases hi : i.1 < l
        · simp [e, hi]
        · simp [e, hi, hv i (not_lt.mp hi)]⟩⟩
  have hcomp : (Matrix.toLin' A).comp e =
      Matrix.toLin' (Matrix.of fun i (j : Fin l) ↦ A i ⟨j.1, by omega⟩) :=
    (Pi.basisFun F (Fin l)).ext fun j ↦ funext fun i ↦ by
      have hej : e (Pi.single j 1) = Pi.single (⟨j.1, by omega⟩ : Fin N) 1 := funext fun k ↦ by
        by_cases hk : k.1 < l
        · simp [e, hk, Pi.single_apply, Fin.ext_iff]
        · simp [e, hk, Fin.ext_iff, show k.1 ≠ j.1 by omega]
      simp [LinearMap.comp_apply, Pi.basisFun_apply, hej, Matrix.toLin'_apply]
  rw [← hcomp, LinearMap.range_comp, he_range]

private lemma isClosed_quotient_of_isClosed_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P H : Subgroup G) (hcl : IsClosed ((P : Set G) * (H : Set G))) :
    IsClosed ((Quotient.mk (QuotientGroup.leftRel P)) '' ((H : Set G) * (P : Set G))) := by
  rw [← (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel P)).isClosed_preimage]
  have hpre : (Quotient.mk (QuotientGroup.leftRel P)) ⁻¹'
      ((Quotient.mk (QuotientGroup.leftRel P)) '' ((H : Set G) * (P : Set G))) =
      (fun g : G ↦ g⁻¹) ⁻¹' ((P : Set G) * (H : Set G)) := by
    ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_mul, SetLike.mem_coe]
    exact ⟨fun ⟨_, ⟨h, hh, p, hp, rfl⟩, hrel⟩ ↦
        ⟨(p * ((h * p)⁻¹ * g))⁻¹, Subgroup.inv_mem _ (Subgroup.mul_mem _ hp
          (QuotientGroup.leftRel_apply.mp (Quotient.exact' hrel))),
          h⁻¹, Subgroup.inv_mem _ hh, by group⟩,
      fun ⟨p, hp, h, hh, hEq⟩ ↦ ⟨g, ⟨h⁻¹, Subgroup.inv_mem _ hh, p⁻¹, Subgroup.inv_mem _ hp, by
        simpa [_root_.mul_inv_rev] using congrArg Inv.inv hEq⟩, rfl⟩⟩
  change IsClosed ((Quotient.mk (QuotientGroup.leftRel P)) ⁻¹' _)
  rw [hpre]; exact hcl.preimage continuous_inv

/-- Canonical embedding $F^{2n} \hookrightarrow F^{2n+1}$ extending by zero in the last entry. -/
def liftOdd (F : Type*) [Field F] (n : ℕ) :
    (Fin (2 * n) → F) →ₗ[F] (Fin (2 * n + 1) → F) where
  toFun v i := if hi : i.1 < 2 * n then v ⟨i.1, hi⟩ else 0
  map_add' _ _ := funext fun i ↦ by dsimp; split_ifs <;> simp
  map_smul' _ _ := funext fun i ↦ by dsimp; split_ifs <;> simp

/-- Defining formula for `PadicGL.liftOdd`. -/
lemma liftOdd_def (F : Type*) [Field F] (n : ℕ) :
    (liftOdd F n : (Fin (2 * n) → F) → Fin (2 * n + 1) → F) =
      fun v i ↦ if hi : i.1 < 2 * n then v ⟨i.1, hi⟩ else 0 := rfl

@[simp, grind =] lemma liftOdd_apply {F : Type*} [Field F] (n : ℕ) (v : Fin (2 * n) → F)
    (i : Fin (2 * n + 1)) :
    liftOdd F n v i = if hi : i.1 < 2 * n then v ⟨i.1, hi⟩ else 0 := rfl

/-- Canonical projection $F^{2n+1} \twoheadrightarrow F^{2n}$ dropping the last coordinate. -/
def projOdd (F : Type*) [Field F] (n : ℕ) :
    (Fin (2 * n + 1) → F) →ₗ[F] (Fin (2 * n) → F) where
  toFun v i := v ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining formula for `PadicGL.projOdd`. -/
lemma projOdd_def (F : Type*) [Field F] (n : ℕ) :
    (projOdd F n : (Fin (2 * n + 1) → F) → Fin (2 * n) → F) =
      fun v i ↦ v ⟨i.1, by omega⟩ := rfl

@[simp, grind =] lemma projOdd_apply {F : Type*} [Field F] (n : ℕ) (v : Fin (2 * n + 1) → F)
    (i : Fin (2 * n)) :
    projOdd F n v i = v ⟨i.1, by omega⟩ := rfl

@[simp] lemma projOdd_liftOdd {F : Type*} [Field F] (n : ℕ) (v : Fin (2 * n) → F) :
    projOdd F n (liftOdd F n v) = v := funext fun i ↦ by simp [i.2]

lemma liftOdd_projOdd_of_last_zero {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin (2 * n + 1) → F)} (hW : ∀ v ∈ W, v ⟨2 * n, by omega⟩ = 0) :
    (W.map (projOdd F n)).map (liftOdd F n) = W ∧
      finrank F (W.map (projOdd F n)) = finrank F W := by
  have hlp : ∀ w ∈ W, liftOdd F n (projOdd F n w) = w := fun w hw ↦ funext fun i ↦ by
    by_cases hi : i.1 < 2 * n
    · simp [hi]
    · rw [show i = ⟨2 * n, by omega⟩ from Fin.ext (by dsimp; omega)]; simp [hW w hw]
  have hmap : (W.map (projOdd F n)).map (liftOdd F n) = W := by
    ext v; simp only [Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hEq⟩ ↦ hEq ▸ (hlp w hw).symm ▸ hw,
      fun hv ↦ ⟨projOdd F n v, ⟨v, hv, rfl⟩, hlp v hv⟩⟩
  have hinj : Function.Injective (liftOdd F n) := fun _ _ hxy ↦ funext fun i ↦ by
    simpa [i.2] using congrFun hxy ⟨i.1, by omega⟩
  have h1 := (Submodule.equivMapOfInjective (liftOdd F n) hinj (W.map (projOdd F n))).finrank_eq
  rw [hmap] at h1; exact ⟨hmap, h1⟩

lemma liftOdd_embedUpperLeft {F : Type*} [Field F] {n : ℕ}
    (h : GL (Fin (2 * n)) F) (v : Fin (2 * n) → F) :
    (embedUpperLeft (2 * n) h).val.mulVec (liftOdd F n v) = liftOdd F n (h.val.mulVec v) := by
  ext i; simp only [Matrix.mulVec, dotProduct, embedUpperLeft_apply, embedBlockDiag_apply,
    liftOdd_apply]; rw [Fin.sum_univ_castSucc]
  by_cases hi : i.1 < 2 * n <;> simp [hi, Fin.is_lt]

lemma stdSpan_map_liftOdd {F : Type*} [Field F] {n l : ℕ} (hl : l ≤ 2 * n) :
    (stdSpan F (N := 2 * n) l).map (liftOdd F n) = stdSpan F (N := 2 * n + 1) l := by
  ext v; simp only [Submodule.mem_map, mem_stdSpan_iff]
  refine ⟨fun ⟨w, hw, hwe⟩ i hi ↦ hwe ▸ by
      by_cases hlt : i.1 < 2 * n
      · simp [hlt, hw ⟨i.1, hlt⟩ hi]
      · simp [hlt],
    fun hv ↦ ⟨projOdd F n v, fun i hi ↦ hv ⟨i.1, by omega⟩ hi, funext fun i ↦ ?_⟩⟩
  by_cases hlt : i.1 < 2 * n
  · simp [hlt]
  · simp [hlt, hv i (by omega)]

/-- Closed-equation characterization of $P_{l, 2n+1-l} \cdot \mathrm{Sp}_{2n}(F)$ ($l \le n$). -/
theorem mem_twoBlockParabolic_mul_antiDiagSymplecticOdd_iff (F : Type*) [Field F]
    {n l : ℕ} (hl : l ≤ n) (g : GL (Fin (2 * n + 1)) F) :
    g ∈ (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set (GL (Fin (2 * n + 1)) F)) *
        (antiDiagSymplecticOdd F n : Set (GL (Fin (2 * n + 1)) F)) ↔
      (∀ j : Fin l, g.inv ⟨2 * n, by omega⟩ ⟨j.1, by omega⟩ = 0) ∧
      (let B : Matrix (Fin (2 * n)) (Fin l) F :=
          Matrix.of fun i j ↦ g.inv ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
       Bᵀ * antiDiagJ F n * B = 0) := by
  rw [mem_twoBlockParabolicFin_mul_iff]
  let B : Matrix (Fin (2 * n)) (Fin l) F :=
    Matrix.of fun i j ↦ g.inv ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let W0 : Submodule F (Fin (2 * n + 1) → F) :=
    (stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' g.inv)
  have hrange : LinearMap.range (Matrix.toLin' B) = W0.map (projOdd F n) := by
    let G0 : Matrix (Fin (2 * n)) (Fin (2 * n + 1)) F :=
      Matrix.of fun i j ↦ g.inv ⟨i.1, by omega⟩ j
    have hcomp : Matrix.toLin' G0 = (projOdd F n).comp (Matrix.toLin' g.inv) :=
      LinearMap.ext fun _ ↦ rfl
    exact (range_firstCols (by omega) G0).trans (by rw [hcomp, Submodule.map_comp])
  change (∃ h ∈ antiDiagSymplecticOdd F n, W0 = _) ↔
    (∀ j : Fin l, g.inv ⟨2 * n, by omega⟩ ⟨j.1, by omega⟩ = 0) ∧ Bᵀ * antiDiagJ F n * B = 0
  rw [← isTotallyIsotropic_range_iff B, hrange]; constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, heq⟩
    have hW0_eq : W0 = ((stdSpan F (N := 2 * n) l).map (Matrix.toLin' h.val)).map
        (liftOdd F n) := by
      rw [heq, ← stdSpan_map_liftOdd (by omega), ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; exact LinearMap.ext fun v ↦ liftOdd_embedUpperLeft h v
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hcol : g.inv.mulVec (Pi.single ⟨j.1, by omega⟩ 1) ∈ W0 :=
        Submodule.mem_map_of_mem ((mem_stdSpan_iff F).mpr fun i hi ↦
          Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1)
      rw [hW0_eq] at hcol; rcases hcol with ⟨w, -, hw⟩
      simpa [Matrix.mulVec_single_one] using (congrFun hw ⟨2 * n, by omega⟩).symm
    · rw [hW0_eq, ← Submodule.map_comp, show (projOdd F n).comp (liftOdd F n) = LinearMap.id from
        LinearMap.ext (projOdd_liftOdd n), Submodule.map_id]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      change symplecticBilinForm F n (h.val.mulVec u) (h.val.mulVec v) = 0
      rw [symplecticBilinForm_mulVec_of_mem hh,
        isTotallyIsotropic_antiDiagSymplectic_stdSpan F hl u hu v hv]
  · rintro ⟨hc, hW_iso⟩
    have hW0_last : ∀ v ∈ W0, v ⟨2 * n, by omega⟩ = 0 := by
      rintro _ ⟨x, hx, rfl⟩; change (g.inv.mulVec x) ⟨2 * n, by omega⟩ = 0
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < l
      · rw [hc ⟨k.1, hk⟩, zero_mul]
      · rw [(mem_stdSpan_iff F).mp hx k (not_lt.mp hk), mul_zero]
    obtain ⟨hW_lift, hW_dim0⟩ := liftOdd_projOdd_of_last_zero hW0_last
    have hW_dim : finrank F (W0.map (projOdd F n)) = l := by
      rw [hW_dim0]
      change finrank F ((stdSpan F (N := 2 * n + 1) l).map (Matrix.toLin' g⁻¹.val)) = l
      rw [glToLinEquiv_finrank_map g⁻¹, finrank_stdSpan F (by omega)]
    obtain ⟨h, hh, hmap⟩ := exists_antiDiagSymplectic_map_stdSpan_eq F hl hW_dim hW_iso
    refine ⟨embedUpperLeft (2 * n) h, ⟨h, hh, rfl⟩, ?_⟩
    rw [← hW_lift, ← hmap, ← stdSpan_map_liftOdd (by omega),
      ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; exact LinearMap.ext fun v ↦ (liftOdd_embedUpperLeft h v).symm

/-- Closedness of $P_{l, 2n+1-l} \cdot \mathrm{Sp}_{2n}(F)$ in $\mathrm{GL}_{2n+1}(F)$ ($l \le n$)
over any $T_1$ topological field $F$. -/
theorem isClosed_twoBlockParabolic_mul_antiDiagSymplecticOdd (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] [IsTopologicalRing F] {n l : ℕ} (hl : l ≤ n) :
    IsClosed ((twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set (GL (Fin (2 * n + 1)) F)) *
      (antiDiagSymplecticOdd F n : Set (GL (Fin (2 * n + 1)) F))) := by
  let Bmap : GL (Fin (2 * n + 1)) F → Matrix (Fin (2 * n)) (Fin l) F :=
    fun g ↦ Matrix.of fun i j ↦ g.inv ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hcont_inv : Continuous fun g : GL (Fin (2 * n + 1)) F ↦ g.inv := Units.continuous_coe_inv
  have hcont_B : Continuous Bmap := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (⟨j.1, by omega⟩ : Fin (2 * n + 1))).comp
      ((continuous_apply (⟨i.1, by omega⟩ : Fin (2 * n + 1))).comp hcont_inv)
  have hset : ((twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) :
        Set (GL (Fin (2 * n + 1)) F)) *
      (antiDiagSymplecticOdd F n : Set (GL (Fin (2 * n + 1)) F))) =
      (⋂ j : Fin l, (fun g : GL (Fin (2 * n + 1)) F ↦
        g.inv ⟨2 * n, by omega⟩ ⟨j.1, by omega⟩) ⁻¹' {0}) ∩
      (fun g : GL (Fin (2 * n + 1)) F ↦ (Bmap g)ᵀ * antiDiagJ F n * Bmap g) ⁻¹' {0} := by
    ext g; rw [mem_twoBlockParabolic_mul_antiDiagSymplecticOdd_iff F hl g]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Bmap]
  rw [hset]; exact IsClosed.inter
    (isClosed_iInter fun j ↦ isClosed_singleton.preimage
      ((continuous_apply (⟨j.1, by omega⟩ : Fin (2 * n + 1))).comp
        ((continuous_apply (⟨2 * n, by omega⟩ : Fin (2 * n + 1))).comp hcont_inv)))
    (isClosed_singleton.preimage
      ((hcont_B.matrix_transpose.matrix_mul continuous_const).matrix_mul hcont_B))

/-- Quotient-space closedness of the odd identity orbit in `P_{l,2n+1-l} \ GL_{2n+1}`. -/
theorem isClosed_quotient_twoBlockParabolic_mul_antiDiagSymplecticOdd (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] [IsTopologicalRing F] {n l : ℕ} (hl : l ≤ n) :
    IsClosed ((Quotient.mk (QuotientGroup.leftRel
        (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1)))) ''
      ((antiDiagSymplecticOdd F n : Set (GL (Fin (2 * n + 1)) F)) *
        (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set (GL (Fin (2 * n + 1)) F)))) :=
  isClosed_quotient_of_isClosed_mul _ _
    (isClosed_twoBlockParabolic_mul_antiDiagSymplecticOdd F hl)

/-- Closed-equation characterization of $P_{n,n} \cdot P(\mathrm{Sp}_{2n})$ ($n \ge 1$). -/
theorem mem_twoBlockParabolic_mul_symplecticMirabolic_iff (F : Type*) [Field F]
    {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin (2 * n)) F) :
    g ∈ (twoBlockParabolicFin F n (by omega : n ≤ 2 * n) : Set (GL (Fin (2 * n)) F)) *
        (symplecticMirabolic F n : Set (GL (Fin (2 * n)) F)) ↔
      (let A : Matrix (Fin (2 * n)) (Fin n) F := Matrix.of fun i j ↦ g.inv i ⟨j.1, by omega⟩
       Aᵀ * antiDiagJ F n * A = 0) ∧
      (∀ i : Fin (2 * n), n ≤ i.1 → g.val i ⟨0, by omega⟩ = 0) := by
  rw [mem_twoBlockParabolicFin_mul_iff]
  let A : Matrix (Fin (2 * n)) (Fin n) F := Matrix.of fun i j ↦ g.inv i ⟨j.1, by omega⟩
  let W : Submodule F (Fin (2 * n) → F) := (stdSpan F (N := 2 * n) n).map (Matrix.toLin' g.inv)
  change (∃ h ∈ symplecticMirabolic F n, W = _) ↔
    Aᵀ * antiDiagJ F n * A = 0 ∧ ∀ i : Fin (2 * n), n ≤ i.1 → g.val i ⟨0, by omega⟩ = 0
  rw [← isTotallyIsotropic_range_iff A, range_firstCols (by omega)]
  let e1 : Fin (2 * n) → F := Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (1 : F)
  have he1_E : e1 ∈ stdSpan F (N := 2 * n) n := (mem_stdSpan_iff F).mpr fun i hi ↦
    Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1
  constructor
  · rintro ⟨h, hh, heq⟩; refine ⟨?_, fun i hi ↦ ?_⟩
    · change IsTotallyIsotropicAntiDiagSymplectic F W; rw [heq]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      change symplecticBilinForm F n (h.val.mulVec u) (h.val.mulVec v) = 0
      rw [symplecticBilinForm_mulVec_of_mem hh.1,
        isTotallyIsotropic_antiDiagSymplectic_stdSpan F le_rfl u hu v hv]
    · rcases (heq.symm ▸ ⟨e1, he1_E, hh.2 (by omega)⟩ : e1 ∈ W) with ⟨x, hx, hx_eq⟩
      have hge1 : g.val.mulVec e1 = x := by
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, g.val_inv] using
          (congrArg (Matrix.toLin' g.val) hx_eq).symm
      have h0 := (mem_stdSpan_iff F).mp hx i hi
      rw [← hge1, Matrix.mulVec_single_one, Matrix.col_apply] at h0; exact h0
  · rintro ⟨hW_iso, hcol0⟩
    have hW_dim : finrank F W = n := by
      change finrank F ((stdSpan F (N := 2 * n) n).map (Matrix.toLin' g⁻¹.val)) = n
      rw [glToLinEquiv_finrank_map g⁻¹, finrank_stdSpan F (by omega)]
    have he1_W : e1 ∈ W := ⟨g.val.mulVec e1, (mem_stdSpan_iff F).mpr fun i hi ↦ by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]; exact hcol0 i hi,
      by change g.inv.mulVec (g.val.mulVec e1) = e1
         rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]⟩
    obtain ⟨h, hh, hmap⟩ := exists_symplecticMirabolic_map_stdSpan_eq F hn hW_dim hW_iso he1_W
    exact ⟨h, hh, hmap.symm⟩

/-- Closedness of $P_{n,n} \cdot P(\mathrm{Sp}_{2n})$ in $\mathrm{GL}_{2n}(F)$ ($n \ge 1$) over
any $T_1$ topological field $F$. -/
theorem isClosed_twoBlockParabolic_mul_symplecticMirabolic (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] [IsTopologicalRing F] {n : ℕ} (hn : 1 ≤ n) :
    IsClosed ((twoBlockParabolicFin F n (by omega : n ≤ 2 * n) : Set (GL (Fin (2 * n)) F)) *
      (symplecticMirabolic F n : Set (GL (Fin (2 * n)) F))) := by
  let Amap : GL (Fin (2 * n)) F → Matrix (Fin (2 * n)) (Fin n) F :=
    fun g ↦ Matrix.of fun i j ↦ g.inv i ⟨j.1, by omega⟩
  have hcont_inv : Continuous fun g : GL (Fin (2 * n)) F ↦ g.inv := Units.continuous_coe_inv
  have hcont_val : Continuous fun g : GL (Fin (2 * n)) F ↦ g.val := Units.continuous_val
  have hcont_A : Continuous Amap := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (⟨j.1, by omega⟩ : Fin (2 * n))).comp ((continuous_apply i).comp hcont_inv)
  have hset : ((twoBlockParabolicFin F n (by omega : n ≤ 2 * n) : Set (GL (Fin (2 * n)) F)) *
      (symplecticMirabolic F n : Set (GL (Fin (2 * n)) F))) =
      ((fun g : GL (Fin (2 * n)) F ↦ (Amap g)ᵀ * antiDiagJ F n * Amap g) ⁻¹' {0}) ∩
      (⋂ i : Fin (2 * n), ⋂ _ : n ≤ i.1,
        (fun g : GL (Fin (2 * n)) F ↦ g.val i ⟨0, by omega⟩) ⁻¹' {0}) := by
    ext g; rw [mem_twoBlockParabolic_mul_symplecticMirabolic_iff F hn g]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Amap]
  rw [hset]; exact IsClosed.inter
    (isClosed_singleton.preimage
      ((hcont_A.matrix_transpose.matrix_mul continuous_const).matrix_mul hcont_A))
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage
      ((continuous_apply (⟨0, by omega⟩ : Fin (2 * n))).comp
        ((continuous_apply i).comp hcont_val)))

/-- Quotient-space closedness of the even identity orbit in `P_{n,n} \ GL_{2n}`. -/
theorem isClosed_quotient_twoBlockParabolic_mul_symplecticMirabolic (F : Type*) [Field F]
    [TopologicalSpace F] [T1Space F] [IsTopologicalRing F] {n : ℕ} (hn : 1 ≤ n) :
    IsClosed ((Quotient.mk (QuotientGroup.leftRel
        (twoBlockParabolicFin F n (by omega : n ≤ 2 * n)))) ''
      ((symplecticMirabolic F n : Set (GL (Fin (2 * n)) F)) *
        (twoBlockParabolicFin F n (by omega : n ≤ 2 * n) : Set (GL (Fin (2 * n)) F)))) :=
  isClosed_quotient_of_isClosed_mul _ _
    (isClosed_twoBlockParabolic_mul_symplecticMirabolic F hn)
end ClosedIdentityOrbits

/-! ### Section 3: Witt Grassmannian orbits and mirabolic shear factorization -/

section GrassmannAndMirabolic
/-- Permutation matrix unit in $\mathrm{GL}_N(R)$ associated to `σ : Equiv.Perm (Fin N)`. -/
def permUnit (R : Type*) [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N)) : GL (Fin N) R where
  val := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  inv := Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm i)
      (fun k _ hk ↦ by simp [show i ≠ σ k from fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Equiv.apply_symm_apply]
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)
      (fun k _ hk ↦ by simp [show i ≠ σ.symm k from fun h ↦ hk ((Equiv.symm_apply_eq σ).mp h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Equiv.symm_apply_apply]

/-- Defining matrix formula for `PadicGL.permUnit`. -/
lemma permUnit_def (R : Type*) [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permUnit R σ).val = Matrix.of fun i j : Fin N ↦ if i = σ j then 1 else 0 := rfl

@[simp, grind =] lemma permUnit_apply {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i j : Fin N) : (permUnit R σ).val i j = if i = σ j then 1 else 0 := rfl

@[simp] lemma permUnit_inv_apply {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i j : Fin N) : (permUnit R σ)⁻¹.val i j = if i = σ.symm j then 1 else 0 := rfl

lemma permUnit_mulVec {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (u : Fin N → R) (i : Fin N) : ((permUnit R σ).val.mulVec u) i = u (σ.symm i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ.symm i) (fun k _ hk ↦ by
    simp [permUnit_apply, show i ≠ σ k from fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h.symm)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [permUnit_apply]

lemma permUnit_mulVec_single {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (j : Fin N) : (permUnit R σ).val.mulVec (Pi.single j 1) = Pi.single (σ j) 1 := by
  ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [permUnit_apply, Pi.single_apply]

lemma permUnit_conj_apply {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (M : GL (Fin N) R) (i j : Fin N) :
    (permUnit R σ * M * (permUnit R σ)⁻¹).val i j = M.val (σ.symm i) (σ.symm j) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)
    (fun k _ hk ↦ by change _ * (if k = σ.symm j then 1 else 0) = 0; simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)
    (fun k _ hk ↦ by
      simp [permUnit_apply, show i ≠ σ k from fun h ↦ hk ((Equiv.eq_symm_apply σ).mpr h.symm)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  change (if i = σ (σ.symm i) then 1 else 0) * M.val (σ.symm i) (σ.symm j) *
    (if σ.symm j = σ.symm j then 1 else 0) = _; simp

/-- Involution on `Fin (2 * n)` swapping `k - 1 - j` and `2 * n - 1 - j` for `0 ≤ j < a`. -/
def grassmannPerm (n k a : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  let f : Fin (2 * n) → Fin (2 * n) := fun i ↦
    if h : k ≤ n ∧ 2 * a ≤ k then
      if h1 : k - a ≤ i.1 ∧ i.1 < k then ⟨2 * n - k + i.1, by omega⟩
      else if h2 : 2 * n - a ≤ i.1 then ⟨i.1 - (2 * n - k), by omega⟩ else i
    else i
  have hf_val : ∀ i, (f i).1 = if k ≤ n ∧ 2 * a ≤ k then
      if k - a ≤ i.1 ∧ i.1 < k then 2 * n - k + i.1
      else if 2 * n - a ≤ i.1 then i.1 - (2 * n - k) else i.1 else i.1 :=
    fun i ↦ by dsimp only [f]; split_ifs <;> rfl
  have hinv : Function.Involutive f := fun i ↦ by ext; rw [hf_val, hf_val]; split_ifs <;> omega
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }

/-- Defining formula for `PadicGL.grassmannPerm`. -/
lemma grassmannPerm_def (n k a : ℕ) (i : Fin (2 * n)) :
    (grassmannPerm n k a i).1 = if k ≤ n ∧ 2 * a ≤ k then
      if k - a ≤ i.1 ∧ i.1 < k then 2 * n - k + i.1
      else if 2 * n - a ≤ i.1 then i.1 - (2 * n - k) else i.1 else i.1 := by
  change (if h : k ≤ n ∧ 2 * a ≤ k then
      if h1 : k - a ≤ i.1 ∧ i.1 < k then (⟨2 * n - k + i.1, by omega⟩ : Fin (2 * n))
      else if h2 : 2 * n - a ≤ i.1 then ⟨i.1 - (2 * n - k), by omega⟩ else i
    else i).1 = _
  split_ifs <;> rfl

@[simp] lemma grassmannPerm_symm (n k a : ℕ) :
    (grassmannPerm n k a).symm = grassmannPerm n k a := rfl

@[simp] lemma grassmannPerm_zero (n k : ℕ) : grassmannPerm n k 0 = 1 := by
  ext i; rw [grassmannPerm_def]; simp only [Equiv.Perm.coe_one, id_eq]; split_ifs <;> omega

/-- Witt Grassmannian orbit representative $w_{k,a} \in \mathrm{GL}_{2n}(F)$ ($w_{k,0} = 1$). -/
def grassmannRep (F : Type*) [Field F] (n k a : ℕ) : GL (Fin (2 * n)) F :=
  permUnit F (grassmannPerm n k a)

/-- Defining matrix formula for `PadicGL.grassmannRep`. -/
lemma grassmannRep_def (F : Type*) [Field F] (n k a : ℕ) :
    (grassmannRep F n k a).val =
      Matrix.of fun i j : Fin (2 * n) ↦ if i = grassmannPerm n k a j then 1 else 0 := rfl

@[simp] theorem grassmannRep_zero (F : Type*) [Field F] (n k : ℕ) :
    grassmannRep F n k 0 = 1 := by
  apply Units.ext; ext i j; rw [grassmannRep_def, grassmannPerm_zero]
  simp only [Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Units.val_one, Matrix.one_apply]; rfl

@[simp] theorem grassmannRep_inv (F : Type*) [Field F] (n k a : ℕ) :
    (grassmannRep F n k a)⁻¹ = grassmannRep F n k a := by
  apply Units.ext; ext i j
  change (permUnit F (grassmannPerm n k a)).inv i j = (permUnit F (grassmannPerm n k a)).val i j
  simp only [permUnit, Matrix.of_apply, grassmannPerm_symm]; rfl

/-- The standard Witt model subspace $V_{k,a} = w_{k,a}^{-1} E_k \subseteq F^{2n}$. -/
def grassmannModelSubspace (F : Type*) [Field F] (n k a : ℕ) : Submodule F (Fin (2 * n) → F) :=
  (stdSpan F (N := 2 * n) k).map (Matrix.toLin' (grassmannRep F n k a).inv)

/-- Defining formula for `PadicGL.grassmannModelSubspace`. -/
lemma grassmannModelSubspace_def (F : Type*) [Field F] (n k a : ℕ) :
    grassmannModelSubspace F n k a =
      (stdSpan F (N := 2 * n) k).map (Matrix.toLin' (grassmannRep F n k a).inv) := rfl

/-- Coordinate characterization of membership in `PadicGL.grassmannModelSubspace`. -/
lemma mem_grassmannModelSubspace_iff {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) (v : Fin (2 * n) → F) :
    v ∈ grassmannModelSubspace F n k a ↔
      ∀ i : Fin (2 * n), k - a ≤ i.1 → i.1 < 2 * n - a → v i = 0 := by
  have hinv : (grassmannRep F n k a).inv = (grassmannRep F n k a).val :=
    congrArg Units.val (grassmannRep_inv F n k a)
  rw [grassmannModelSubspace_def, hinv]
  refine ⟨fun ⟨u, hu, hve⟩ i hi1 hi2 ↦ hve ▸ by
      change ((permUnit F (grassmannPerm n k a)).val.mulVec u) i = 0
      rw [permUnit_mulVec, grassmannPerm_symm]; apply (mem_stdSpan_iff F).mp hu
      rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega,
    fun hv ↦ ⟨fun i ↦ v (grassmannPerm n k a i), (mem_stdSpan_iff F).mpr fun i hi ↦ hv _
      (by rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega)
      (by rw [grassmannPerm_def]; simp only [hk, ha, and_self, ↓reduceIte]; split_ifs <;> omega),
      funext fun i ↦ ?_⟩⟩
  change ((permUnit F (grassmannPerm n k a)).val.mulVec _) i = v i
  rw [permUnit_mulVec, grassmannPerm_symm]
  exact congrArg v ((grassmannPerm n k a).apply_symm_apply i)

/-- Coordinate characterization of the symplectic radical $V_{k,a} \cap V_{k,a}^\perp$. -/
lemma mem_radical_grassmannModel_iff {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) (v : Fin (2 * n) → F) :
    v ∈ grassmannModelSubspace F n k a ⊓
        (symplecticBilinForm F n).orthogonal (grassmannModelSubspace F n k a) ↔
      ∀ i : Fin (2 * n), (i.1 < a ∨ k - a ≤ i.1) → v i = 0 := by
  constructor
  · rintro ⟨hvV, hvO⟩ i hi
    by_cases hi_mid : k - a ≤ i.1 ∧ i.1 < 2 * n - a
    · exact (mem_grassmannModelSubspace_iff hk ha v).mp hvV i hi_mid.1 hi_mid.2
    · have horth := LinearMap.BilinForm.mem_orthogonal_iff.mp hvO (Pi.single i.rev 1) <|
        (mem_grassmannModelSubspace_iff hk ha _).mpr fun j hj1 hj2 ↦
          Pi.single_eq_of_ne (fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega) 1
      rw [symplecticBilinForm_apply, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [antiDiagJ_apply, Fin.val_rev]
          simp [show 2 * n - (i.1 + 1) + j.1 ≠ 2 * n - 1 from fun h ↦ hj (Fin.ext (by omega))])
        (fun h ↦ absurd (Finset.mem_univ _) h), antiDiagJ_apply, Fin.val_rev] at horth
      have hsum : 2 * n - (i.1 + 1) + i.1 = 2 * n - 1 := by omega
      by_cases hlt : 2 * n - (i.1 + 1) < n
      · simpa only [hlt, hsum, ↓reduceIte, one_mul] using horth
      · simpa only [hlt, hsum, ↓reduceIte, neg_one_mul, neg_eq_zero] using horth
  · intro hv
    refine ⟨(mem_grassmannModelSubspace_iff hk ha v).mpr fun i hi1 _ ↦ hv i (Or.inr hi1),
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_⟩
    rw [symplecticBilinForm_apply, dotProduct]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hwi : k - a ≤ i.1 ∧ i.1 < 2 * n - a
    · rw [(mem_grassmannModelSubspace_iff hk ha w).mp hw i hwi.1 hwi.2, zero_mul]
    · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero (fun j _ ↦ by
        by_cases hj : j.1 < a ∨ k - a ≤ j.1
        · rw [hv j hj, mul_zero]
        · rw [antiDiagJ_apply]; simp [show i.1 + j.1 ≠ 2 * n - 1 by omega]), mul_zero]

private lemma finrank_radical_grassmannModel {F : Type*} [Field F] {n k a : ℕ}
    (hk : k ≤ n) (ha : 2 * a ≤ k) :
    finrank F ↥(grassmannModelSubspace F n k a ⊓
      (symplecticBilinForm F n).orthogonal (grassmannModelSubspace F n k a)) = k - 2 * a := by
  refine (LinearEquiv.finrank_eq (R := F) (M := Fin (k - 2 * a) → F) ?_).symm.trans
    (finrank_fin_fun F)
  exact { toFun := fun c ↦ ⟨fun i ↦ if hi : a ≤ i.1 ∧ i.1 < k - a then c ⟨i.1 - a, by omega⟩
            else 0, (mem_radical_grassmannModel_iff hk ha _).mpr fun i hi ↦ by
              simp [show ¬ (a ≤ i.1 ∧ i.1 < k - a) by omega]⟩
          invFun := fun v j ↦ v.1 ⟨a + j.1, by omega⟩
          map_add' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp
          map_smul' := fun _ _ ↦ Subtype.ext <| funext fun i ↦ by dsimp; split_ifs <;> simp
          left_inv := fun _ ↦ funext fun j ↦ by simp [show a ≤ a + j.1 ∧ a + j.1 < k - a by omega]
          right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
            by_cases hi : a ≤ i.1 ∧ i.1 < k - a
            · simp [hi, Nat.add_sub_cancel' hi.1]
            · simp [hi, (mem_radical_grassmannModel_iff hk ha v.1).mp v.2 i (by omega)] }

private lemma finrank_radical_of_map_eq {F : Type*} [Field F] {n k c : ℕ}
    (hk : k ≤ n) (hc : c ≤ k / 2) {h : GL (Fin (2 * n)) F} (hh : h ∈ antiDiagSymplectic F n)
    {W : Submodule F (Fin (2 * n) → F)}
    (hmap : (grassmannModelSubspace F n k c).map (Matrix.toLin' h.val) = W) :
    finrank F ↥(W ⊓ (symplecticBilinForm F n).orthogonal W) = k - 2 * c := by
  let B := symplecticBilinForm F n; let Vc := grassmannModelSubspace F n k c
  have hrad : (Vc ⊓ B.orthogonal Vc).map (glToLinEquiv h).toLinearMap = W ⊓ B.orthogonal W := by
    ext z; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun ⟨u, ⟨huV, huO⟩, hzu⟩ ↦ hzu ▸ ⟨hmap ▸ Submodule.mem_map_of_mem huV, fun y hy ↦ by
        rw [← hmap] at hy; rcases hy with ⟨z0, hz0, rfl⟩
        exact (symplecticBilinForm_mulVec_of_mem hh z0 u).trans (huO z0 hz0)⟩,
      fun ⟨hzW, hzO⟩ ↦ ?_⟩
    rcases (hmap ▸ hzW : z ∈ Vc.map (Matrix.toLin' h.val)) with ⟨u, huV, rfl⟩
    exact ⟨u, ⟨huV, fun y hyV ↦ (symplecticBilinForm_mulVec_of_mem hh y u).symm ▸
      hzO _ (hmap ▸ Submodule.mem_map_of_mem hyV)⟩, rfl⟩
  rw [← hrad, LinearEquiv.finrank_map_eq, finrank_radical_grassmannModel hk (by omega)]

/-- **Witt Grassmannian orbit decomposition**: for $k \le n$, every $g \in \mathrm{GL}_{2n}(F)$
lies in $P_{k,2n-k} w_{k,a} \mathrm{Sp}_{2n}(F)$ for a unique $a \le k / 2$. -/
theorem wittGrassmannOrbit_decomp (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    (g : GL (Fin (2 * n)) F) :
    ∃! a : ℕ, a ≤ k / 2 ∧
      g ∈ (twoBlockParabolicFin F k (by omega : k ≤ 2 * n) : Set (GL (Fin (2 * n)) F)) *
        {grassmannRep F n k a} * (antiDiagSymplectic F n : Set (GL (Fin (2 * n)) F)) := by
  let B := symplecticBilinForm F n
  let W : Submodule F (Fin (2 * n) → F) := (stdSpan F (N := 2 * n) k).map (Matrix.toLin' g.inv)
  have hW_dim : finrank F W = k := by
    change finrank F ((stdSpan F (N := 2 * n) k).map (Matrix.toLin' g⁻¹.val)) = k
    rw [glToLinEquiv_finrank_map g⁻¹, finrank_stdSpan F (by omega)]
  have hB_alt : B.IsAlt := symplecticBilinForm_isAlt F n
  have hker_eq : ∀ U : Submodule F (Fin (2 * n) → F),
      finrank F ↥(LinearMap.ker (B.restrict U)) = finrank F ↥(U ⊓ B.orthogonal U) := fun U ↦
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
          hB_alt.isRefl x.1.1 y (LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) ⟨y, hy⟩)⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
          hB_alt.isRefl y.1 x.1 (LinearMap.BilinForm.mem_orthogonal_iff.mp x.2.2 y.1 y.2)⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hBW_alt : (B.restrict W).IsAlt := fun x ↦ hB_alt x.1
  have hBW_refl : (B.restrict W).IsRefl := hBW_alt.isRefl
  obtain ⟨a, ha_eq⟩ := (hBW_refl.isAlt_quotientKer_iff.mpr hBW_alt).even_finrank
    hBW_refl.nondegenerate_quotientKer
  have hsum_dim := Submodule.finrank_quotient_add_finrank (LinearMap.ker (B.restrict W))
  rw [hW_dim, hker_eq W, ha_eq] at hsum_dim
  have ha_le : a ≤ k / 2 := by omega
  have hdouble_iff : ∀ b : ℕ, b ≤ k / 2 →
      (g ∈ (twoBlockParabolicFin F k (by omega : k ≤ 2 * n) : Set (GL (Fin (2 * n)) F)) *
        {grassmannRep F n k b} * (antiDiagSymplectic F n : Set (GL (Fin (2 * n)) F)) ↔
        ∃ h ∈ antiDiagSymplectic F n,
          (grassmannModelSubspace F n k b).map (Matrix.toLin' h.val) = W) := fun b _ ↦ by
    simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
    refine ⟨fun ⟨_, ⟨p, hp, _, rfl, rfl⟩, h, hh, hge⟩ ↦ ⟨h⁻¹, Subgroup.inv_mem _ hh, ?_⟩,
      fun ⟨h, hh, heq⟩ ↦ ?_⟩
    · have hp' := (mem_twoBlockParabolicFin_iff_map_stdSpan (by omega) p⁻¹).mp
        (Subgroup.inv_mem _ hp)
      change ((stdSpan F (N := 2 * n) k).map (Matrix.toLin' (grassmannRep F n k b).inv)).map
          (Matrix.toLin' h⁻¹.val) = (stdSpan F (N := 2 * n) k).map (Matrix.toLin' g⁻¹.val)
      rw [← hge, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_toLin'_mul, ← map_toLin'_mul, hp']
      rfl
    · let q : GL (Fin (2 * n)) F := g * h * (grassmannRep F n k b)⁻¹
      have hq : q ∈ twoBlockParabolicFin F k (by omega) := by
        rw [mem_twoBlockParabolicFin_iff_map_stdSpan]; dsimp only [q]
        rw [← map_toLin'_mul, ← map_toLin'_mul]
        change ((grassmannModelSubspace F n k b).map (Matrix.toLin' h.val)).map
          (Matrix.toLin' g.val) = _
        rw [heq]; change ((stdSpan F (N := 2 * n) k).map (Matrix.toLin' g⁻¹.val)).map
          (Matrix.toLin' g.val) = _
        rw [map_toLin'_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
      exact ⟨q * grassmannRep F n k b, ⟨q, hq, grassmannRep F n k b, rfl, rfl⟩,
        h⁻¹, Subgroup.inv_mem _ hh, by dsimp only [q]; group⟩
  refine ⟨a, ⟨ha_le, (hdouble_iff a ha_le).mpr ?_⟩, fun b ⟨hb_le, hmem_b⟩ ↦ ?_⟩
  · let V := grassmannModelSubspace F n k a
    have hV_dim : finrank F V = k := by
      change finrank F ((stdSpan F (N := 2 * n) k).map (Matrix.toLin' (grassmannRep F n k a)⁻¹.val))
        = k
      rw [glToLinEquiv_finrank_map (grassmannRep F n k a)⁻¹, finrank_stdSpan F (by omega)]
    have hBV_alt : (B.restrict V).IsAlt := fun x ↦ hB_alt x.1
    have hBV_refl : (B.restrict V).IsRefl := hBV_alt.isRefl
    have hqV : finrank F (↥V ⧸ LinearMap.ker (B.restrict V)) = 2 * a := by
      have hs := Submodule.finrank_quotient_add_finrank (LinearMap.ker (B.restrict V))
      rw [hV_dim, hker_eq V, finrank_radical_grassmannModel hk (by omega)] at hs; omega
    obtain ⟨m1, b1, hb1⟩ := (hBV_refl.isAlt_quotientKer_iff.mpr hBV_alt).exists_basis_toMatrix_eq_J
      hBV_refl.nondegenerate_quotientKer
    obtain ⟨m2, b2, hb2⟩ := (hBW_refl.isAlt_quotientKer_iff.mpr hBW_alt).exists_basis_toMatrix_eq_J
      hBW_refl.nondegenerate_quotientKer
    have hm1 : m1 = a := by
      have hc := finrank_eq_card_basis b1; rw [hqV, Fintype.card_sum, Fintype.card_fin] at hc; omega
    have hm2 : m2 = a := by
      have hc := finrank_eq_card_basis b2
      rw [ha_eq, Fintype.card_sum, Fintype.card_fin] at hc; omega
    subst hm1; subst hm2
    obtain ⟨eIso⟩ := (hBV_refl.equivalent_iff_quotientKer_equivalent hBW_refl
      (hV_dim.trans hW_dim.symm)).mpr ⟨b1.isometryEquivOfToMatrixEq b2 (hb1.trans hb2.symm)⟩
    obtain ⟨h, hh, hheq⟩ := exists_antiDiagSymplectic_extend F
      (W.subtype.comp eIso.toLinearEquiv.toLinearMap) (W.injective_subtype.comp eIso.injective)
      fun x y ↦ eIso.map_app y x
    exact ⟨h, hh, map_subtype_comp_eq eIso.toLinearEquiv hheq⟩
  · obtain ⟨h, hh, hmap⟩ := (hdouble_iff b hb_le).mp hmem_b
    have hdim_eq := finrank_radical_of_map_eq hk hb_le hh hmap; rw [hdim_eq] at hsum_dim; omega

lemma embedUpperLeft_val {R : Type*} [CommRing R] {r : ℕ} (g : GL (Fin r) R)
    (i j : Fin (r + 1)) :
    (embedUpperLeft r g).val i j =
      if hi : i.1 < r then if hj : j.1 < r then g.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if j.1 < r then 0 else 1 := by
  rw [embedUpperLeft_apply, embedBlockDiag_apply]
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj, show i.1 - r = j.1 - r by omega]

/-- Matrix of the unipotent last-column shear $u(x)$. -/
def unipotentLastColMat (R : Type*) [CommRing R] {m : ℕ} (x : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    if i = j then 1 else if hi : i.1 < m ∧ j.1 = m then x ⟨i.1, hi.1⟩ else 0

private lemma unipotentLastColMat_mul {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) :
    unipotentLastColMat R x * unipotentLastColMat R y = unipotentLastColMat R (x + y) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩ (fun k _ hki ↦ by
      simp [unipotentLastColMat, Fin.ext_iff,
        show i.1 ≠ k.1 from fun h ↦ hki (Fin.ext h.symm), show k.1 ≠ m by omega])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hj : j.1 < m
    · have hj1 : m ≠ j.1 := by omega
      simp [unipotentLastColMat, Fin.ext_iff, hi, hj1, hj1.symm]
    · simp [unipotentLastColMat, Fin.ext_iff, hi, show j.1 = m by omega,
        show i.1 ≠ m by omega, add_comm]
  · have him : i.1 = m := by omega
    rw [Finset.sum_eq_zero (fun k _ ↦ by
      simp [unipotentLastColMat, Fin.ext_iff, him, show m ≠ k.1 by omega]), zero_add]
    simp [unipotentLastColMat, Fin.ext_iff, him]

/-- Unipotent last-column matrix $u(x) = \begin{pmatrix} I_m & x \\ 0 & 1 \end{pmatrix}$. -/
def unipotentLastCol (R : Type*) [CommRing R] {m : ℕ} (x : Fin m → R) : GL (Fin (m + 1)) R :=
  { val := unipotentLastColMat R x, inv := unipotentLastColMat R (-x)
    val_inv := by rw [unipotentLastColMat_mul, add_neg_cancel]; ext i j
                  simp [unipotentLastColMat, Matrix.one_apply]
    inv_val := by rw [unipotentLastColMat_mul, neg_add_cancel]; ext i j
                  simp [unipotentLastColMat, Matrix.one_apply] }

/-- Defining matrix formula for `PadicGL.unipotentLastCol`. -/
lemma unipotentLastCol_def (R : Type*) [CommRing R] {m : ℕ} (x : Fin m → R) :
    (unipotentLastCol R x).val = Matrix.of fun i j : Fin (m + 1) ↦
      if i = j then 1 else if hi : i.1 < m ∧ j.1 = m then x ⟨i.1, hi.1⟩ else 0 := rfl

@[simp, grind =] lemma unipotentLastCol_apply {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R)
    (i j : Fin (m + 1)) :
    (unipotentLastCol R x).val i j =
      if i = j then 1 else if hi : i.1 < m ∧ j.1 = m then x ⟨i.1, hi.1⟩ else 0 := rfl

@[simp] theorem unipotentLastCol_zero (R : Type*) [CommRing R] {m : ℕ} :
    unipotentLastCol R (0 : Fin m → R) = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by simp [unipotentLastCol_apply, Matrix.one_apply]

@[simp] theorem unipotentLastCol_mul (R : Type*) [CommRing R] {m : ℕ} (x y : Fin m → R) :
    unipotentLastCol R x * unipotentLastCol R y = unipotentLastCol R (x + y) :=
  Units.ext (unipotentLastColMat_mul x y)

@[simp] theorem unipotentLastCol_inv (R : Type*) [CommRing R] {m : ℕ} (x : Fin m → R) :
    (unipotentLastCol R x)⁻¹ = unipotentLastCol R (-x) := Units.ext rfl

lemma unipotentLastCol_mulVec {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    ((unipotentLastCol R x).val.mulVec v) i =
      if hi : i.1 < m then v i + x ⟨i.1, hi⟩ * v (Fin.last m) else v i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩ (fun k _ hki ↦ by
      simp [Fin.ext_iff, show i.1 ≠ k.1 from fun h ↦ hki (Fin.ext h.symm), show k.1 ≠ m by omega])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Fin.ext_iff, hi, show i.1 ≠ m by omega]
  · have him : i.1 = m := by omega
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [Fin.ext_iff, him, show m ≠ k.1 by omega]), zero_add,
      show i = Fin.last m from Fin.ext him]; simp

lemma embedUpperLeft_mulVec {R : Type*} [CommRing R] {m : ℕ} (h : GL (Fin m) R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    ((embedUpperLeft m h).val.mulVec v) i =
      if hi : i.1 < m then (h.val.mulVec fun k ↦ v k.castSucc) ⟨i.1, hi⟩ else v (Fin.last m) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · simp [hi, Fin.is_lt, Matrix.mulVec, dotProduct]
  · simp [Fin.is_lt, show i = Fin.last m from Fin.ext (by simp; omega)]

/-- Conjugation law $u(x)\,\mathrm{diag}(h, 1) = \mathrm{diag}(h, 1)\,u(h^{-1} x)$. -/
theorem unipotentLastCol_mul_embedUpperLeft (R : Type*) [CommRing R] {m : ℕ}
    (x : Fin m → R) (h : GL (Fin m) R) :
    unipotentLastCol R x * embedUpperLeft m h =
      embedUpperLeft m h * unipotentLastCol R (h.inv.mulVec x) := by
  have hmv : ∀ v : Fin (m + 1) → R,
      (unipotentLastCol R x * embedUpperLeft m h).val.mulVec v =
        (embedUpperLeft m h * unipotentLastCol R (h.inv.mulVec x)).val.mulVec v := fun v ↦ by
    ext i; rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      unipotentLastCol_mulVec, embedUpperLeft_mulVec]
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte, embedUpperLeft_mulVec,
        unipotentLastCol_mulVec, Fin.val_castSucc, Fin.is_lt]
      have hsplit : (fun k : Fin m ↦ v k.castSucc + (h.inv.mulVec x) k * v (Fin.last m)) =
          (fun k : Fin m ↦ v k.castSucc) + v (Fin.last m) • (h.inv.mulVec x) := by
        ext k; simp [mul_comm]
      rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h.val_inv,
        Matrix.one_mulVec]; simp [mul_comm]
    · simp only [hi, ↓reduceDIte, embedUpperLeft_mulVec, unipotentLastCol_mulVec,
        Fin.val_last, lt_self_iff_false]
  exact Units.ext <| Matrix.ext fun i j ↦ by
    simpa [Matrix.mulVec_single_one] using congrFun (hmv (Pi.single j 1)) i

lemma embedUpperLeft_mul_unipotentLastCol {R : Type*} [CommRing R] {m : ℕ}
    (h : GL (Fin m) R) (x : Fin m → R) :
    embedUpperLeft m h * unipotentLastCol R x =
      unipotentLastCol R (h.val.mulVec x) * embedUpperLeft m h := by
  have h1 := unipotentLastCol_mul_embedUpperLeft R (h.val.mulVec x) h
  simpa [Matrix.mulVec_mulVec, h.inv_val] using h1.symm

lemma unipotentLastCol_mem_mirabolicSubgroup {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) :
    unipotentLastCol R x ∈ mirabolicSubgroup R (m + 1) := by
  rw [mem_mirabolicSubgroup_iff]; intro _ j
  by_cases hj : j.1 = m <;> simp [Fin.ext_iff, hj, Ne.symm]

lemma unipotentLastCol_mem_twoBlockParabolicFin {F : Type*} [Field F] {m a : ℕ}
    (ha : a ≤ m) (x : Fin m → F) :
    unipotentLastCol F x ∈ twoBlockParabolicFin F a (by omega : a ≤ m + 1) := by
  rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
  simp [Fin.ext_iff, show i.1 ≠ j.1 by omega, show j.1 ≠ m by omega]

lemma embedUpperLeft_mem_mirabolicSubgroup {R : Type*} [CommRing R] {m : ℕ}
    (h : GL (Fin m) R) : embedUpperLeft m h ∈ mirabolicSubgroup R (m + 1) := by
  rw [mem_mirabolicSubgroup_iff]; intro _ j
  by_cases hj : j.1 < m
  · simp [hj, show j.1 ≠ m by omega]
  · simp [show j.1 = m by omega]

/-- Factorization of $Q_{m+1}(F)$: every $q \in Q_{m+1}(F)$ is $u(x)\,\mathrm{diag}(h, 1)$. -/
theorem mirabolicSubgroup_factor (F : Type*) [Field F] {m : ℕ} {q : GL (Fin (m + 1)) F}
    (hq : q ∈ mirabolicSubgroup F (m + 1)) :
    ∃ (x : Fin m → F) (h : GL (Fin m) F), q = unipotentLastCol F x * embedUpperLeft m h := by
  have hq_last : ∀ j : Fin (m + 1), q.val ⟨m, by omega⟩ j = if j.1 = m then 1 else 0 :=
    (mem_mirabolicSubgroup_iff F).mp hq (by omega)
  have hqP : q ∈ twoBlockParabolic F m 1 := (mem_twoBlockParabolic_iff_of_field).mpr fun i j _ hj ↦
    by rw [show i = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega), hq_last j]
       simp [show j.1 ≠ m by omega]
  let h : GL (Fin m) F := (twoBlockLeviProj F m 1 ⟨q, hqP⟩).1
  let x : Fin m → F := fun i ↦ q.val i.castSucc (Fin.last m)
  refine ⟨x, h, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩ (fun k _ hki ↦ by
      simp [Fin.ext_iff, show i.1 ≠ k.1 from fun h0 ↦ hki (Fin.ext h0.symm), show k.1 ≠ m by omega])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    by_cases hj : j.1 < m
    · simp [Fin.ext_iff, hi, hj, h, twoBlockLeviProj_fst_apply]
    · rw [show j = Fin.last m from Fin.ext (by simp; omega)]
      simp [Fin.ext_iff, hi, show i.1 ≠ m by omega, x]
  · have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [Fin.ext_iff, him, show m ≠ k.1 by omega]),
      zero_add, him, hq_last j]
    by_cases hj : j.1 < m
    · simp [hj, show j.1 ≠ m by omega]
    · simp [show j.1 = m by omega, show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl]
end GrassmannAndMirabolic

end PadicGL
