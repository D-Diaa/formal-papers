module

public import PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

/-!
# Complete Involution Classification in $\mathrm{Sp}(6, \mathbb{F}_2)$

This module establishes the complete four-class classification of involutions in
$\mathrm{Sp}(6, \mathbb{F}_2)$ (`TauCeti.GLSymplecticFin 3 (ZMod 2)`):

1. **Canonical representatives (`2A`, `2B`, `2C`, `2D`)**:
   transvection `TauCeti.sp6F2Class2ARep` (rank $1$), alternating rank-$2$ involution
   `TauCeti.sp6F2Class2BRep` (from `SymplecticF2`), non-alternating rank-$2$ involution
   `TauCeti.sp6F2Class2CRep`, and rank-$3$ involution `TauCeti.sp6F2Class2DRep`.
2. **Classification theorem (`TauCeti.sp6F2_involution_classification`)**:
   every involution $g \in \mathrm{Sp}(6, \mathbb{F}_2)$ has totally isotropic displacement image
   $\mathrm{im}(g - I)$ of dimension $r \in \{1, 2, 3\}$ with
   $\ker(g - I) = \mathrm{im}(g - I)^\perp$,
   inducing a nonsingular symmetric $r \times r$ matrix over $\mathbb{F}_2$; classifying symmetric
   congruence classes for $r = 1, 2, 3$ places $g$ into one of the four conjugacy classes.
3. **Exact centralizer orders and class-2B characterization**:
   $|C(2A)| = 23040$, $|C(2B)| = 4608$, $|C(2C)| = 1536$, and $|C(2D)| = 384$, yielding
   `TauCeti.isConj_sp6F2Class2BRep_iff_centralizer_card` and sharpness witnesses separating class
   `2A` from class `2B`.

## Main declarations

* `TauCeti.sp6F2Class2ARep`, `TauCeti.sp6F2Class2CRep`, `TauCeti.sp6F2Class2DRep`,
  `TauCeti.sp6_involution_ker_eq_orthogonal`
* `TauCeti.sp6F2_involution_classification`
* `TauCeti.natCard_centralizer_sp6F2Class2ARep`, `TauCeti.natCard_centralizer_sp6F2Class2CRep`,
  `TauCeti.natCard_centralizer_sp6F2Class2DRep`, `TauCeti.natCard_centralizer_eq_of_isConj`
* `TauCeti.isConj_sp6F2Class2BRep_iff_centralizer_card`,
  `TauCeti.orderOf_sp6F2Class2ARep`,
  `TauCeti.not_isConj_symplecticTransvection_sp6F2Class2BRep`
-/

@[expose] public section

open Finset Matrix

namespace TauCeti

section InvolutionClassification

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Concrete class-2A involution representative (a symplectic transvection along $e_0$). -/
def sp6F2Class2ARep : GLSymplecticFin 3 (ZMod 2) :=
  GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1

/-- Definitional expansion of `TauCeti.sp6F2Class2ARep`. -/
theorem sp6F2Class2ARep_def :
    sp6F2Class2ARep =
      GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1 := rfl

/-- Concrete class-2C involution representative $\tau_{e_0,1}\tau_{e_1,1}$ (rank-$2$
non-alternating involution). -/
def sp6F2Class2CRep : GLSymplecticFin 3 (ZMod 2) :=
  GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1 *
    GLSymplecticFin.symplecticTransvection (Pi.single (1 : Fin 6) (1 : ZMod 2)) 1

/-- Definitional expansion of `TauCeti.sp6F2Class2CRep`. -/
theorem sp6F2Class2CRep_def :
    sp6F2Class2CRep =
      GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1 *
        GLSymplecticFin.symplecticTransvection (Pi.single (1 : Fin 6) (1 : ZMod 2)) 1 := rfl

/-- Concrete class-2D involution representative $\tau_{e_0,1}\tau_{e_1,1}\tau_{e_2,1}$ (rank-$3$
involution). -/
def sp6F2Class2DRep : GLSymplecticFin 3 (ZMod 2) :=
  GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1 *
    GLSymplecticFin.symplecticTransvection (Pi.single (1 : Fin 6) (1 : ZMod 2)) 1 *
    GLSymplecticFin.symplecticTransvection (Pi.single (2 : Fin 6) (1 : ZMod 2)) 1

/-- Definitional expansion of `TauCeti.sp6F2Class2DRep`. -/
theorem sp6F2Class2DRep_def :
    sp6F2Class2DRep =
      GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1 *
        GLSymplecticFin.symplecticTransvection (Pi.single (1 : Fin 6) (1 : ZMod 2)) 1 *
        GLSymplecticFin.symplecticTransvection (Pi.single (2 : Fin 6) (1 : ZMod 2)) 1 := rfl

private lemma zmod2_vec_add_cancel {n : Type*} (u v : n → ZMod 2) : u + v + u = v := by
  ext k; simp only [Pi.add_apply]; rw [add_comm (u k), CharTwo.add_cancel_right]

private lemma zmod2_vec_eq_of_add_eq_zero {n : Type*} {u v : n → ZMod 2}
    (h : u + v = 0) : u = v :=
  funext fun k ↦ CharTwo.add_eq_zero.mp (congrFun h k)

private lemma sp6Mat_mulVec_transvection (w v : Fin 6 → ZMod 2) :
    sp6Mat (GLSymplecticFin.symplecticTransvection w 1) *ᵥ v = v + sp6F2Bilin v w • w := by
  rw [show sp6Mat (GLSymplecticFin.symplecticTransvection w 1) *ᵥ v =
      v + ((1 : ZMod 2) * (w ⬝ᵥ (JFin 3 (ZMod 2) *ᵥ v))) • w from
    GLSymplecticFin.coe_symplecticTransvection_mulVec (m := 3) (R := ZMod 2) w 1 v,
    one_mul, ← stdJFinBilin_apply (m := 3) (R := ZMod 2) w v, sp6F2Bilin_comm]

private lemma sp6DispLin_class2A (v : Fin 6 → ZMod 2) :
    sp6DispLin sp6F2Class2ARep v = sp6F2Bilin v (Pi.single 0 1) • Pi.single 0 1 := by
  rw [sp6DispLin_apply, sp6F2Class2ARep_def, sp6Mat_mulVec_transvection, zmod2_vec_add_cancel]

private lemma sp6DispLin_class2C (v : Fin 6 → ZMod 2) :
    sp6DispLin sp6F2Class2CRep v =
      sp6F2Bilin v (Pi.single 0 1) • Pi.single 0 1 +
        sp6F2Bilin v (Pi.single 1 1) • Pi.single 1 1 := by
  have h01 : sp6F2Bilin (Pi.single (1 : Fin 6) 1) (Pi.single 0 1) = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp
  rw [sp6DispLin_apply, sp6F2Class2CRep_def, sp6Mat_mul, ← Matrix.mulVec_mulVec,
    sp6Mat_mulVec_transvection, sp6Mat_mulVec_transvection]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h01, mul_zero, add_zero]
  rw [add_assoc, add_comm _ v, ← add_assoc, zmod2_vec_add_cancel, add_comm]

private lemma sp6DispLin_class2D (v : Fin 6 → ZMod 2) :
    sp6DispLin sp6F2Class2DRep v =
      sp6F2Bilin v (Pi.single 0 1) • Pi.single 0 1 +
        sp6F2Bilin v (Pi.single 1 1) • Pi.single 1 1 +
        sp6F2Bilin v (Pi.single 2 1) • Pi.single 2 1 := by
  have h10 : sp6F2Bilin (Pi.single (1 : Fin 6) 1) (Pi.single 0 1) = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp
  have h20 : sp6F2Bilin (Pi.single (2 : Fin 6) 1) (Pi.single 0 1) = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp
  have h21 : sp6F2Bilin (Pi.single (2 : Fin 6) 1) (Pi.single 1 1) = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp
  rw [sp6DispLin_apply, sp6F2Class2DRep_def, sp6Mat_mul, sp6Mat_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sp6Mat_mulVec_transvection, sp6Mat_mulVec_transvection, sp6Mat_mulVec_transvection]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h10, h20, h21, mul_zero, add_zero]
  ext k; simp only [Pi.add_apply]
  have hcancel : ∀ x a b c : ZMod 2, x + c + b + a + x = a + b + c := fun x a b c ↦ by
    rw [show x + c + b + a + x = (x + x) + (a + b + c) by ring, CharTwo.add_self_eq_zero,
      zero_add]
  exact hcancel _ _ _ _

private lemma sp6_involution_mulVec_involutive {g : GLSymplecticFin 3 (ZMod 2)} (hg : g ^ 2 = 1)
    (v : Fin 6 → ZMod 2) : sp6Mat g *ᵥ (sp6Mat g *ᵥ v) = v := by
  have hg' : g * g = 1 := by rwa [sq] at hg
  have hmat : sp6Mat g * sp6Mat g = 1 := by
    simpa only [sp6Mat_mul, sp6Mat_one] using congrArg sp6Mat hg'
  rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]

private lemma sp6_involution_disp_symm {g : GLSymplecticFin 3 (ZMod 2)} (hg : g ^ 2 = 1)
    (u v : Fin 6 → ZMod 2) : sp6F2Bilin (sp6DispLin g u) v = sp6F2Bilin u (sp6DispLin g v) := by
  rw [sp6DispLin_apply, sp6DispLin_apply, map_add, LinearMap.add_apply, map_add]
  congr 1; conv_lhs => rw [← sp6_involution_mulVec_involutive hg v]
  rw [sp6F2Bilin_map]

/-- For any involution $g \in \mathrm{Sp}(6, \mathbb{F}_2)$, the kernel of $g - I$ equals the
symplectic orthogonal complement of its image $\mathrm{im}(g - I)$. -/
theorem sp6_involution_ker_eq_orthogonal {g : GLSymplecticFin 3 (ZMod 2)} (hg : g ^ 2 = 1) :
    LinearMap.ker (sp6DispLin g) = sp6F2Bilin.orthogonal (LinearMap.range (sp6DispLin g)) := by
  ext v; simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range]
  refine ⟨by rintro hv _ ⟨u, rfl⟩; rw [sp6_involution_disp_symm hg, hv, map_zero], fun h ↦ ?_⟩
  exact (nondegenerate_stdJFinBilin 3 (ZMod 2)).2 _ fun u ↦ by
    rw [← sp6_involution_disp_symm hg]; exact h _ ⟨u, rfl⟩

private lemma sp6_involution_disp_sq_zero {g : GLSymplecticFin 3 (ZMod 2)} (hg : g ^ 2 = 1)
    (v : Fin 6 → ZMod 2) : sp6DispLin g (sp6DispLin g v) = 0 := by
  rw [sp6DispLin_apply, sp6DispLin_apply, Matrix.mulVec_add, sp6_involution_mulVec_involutive hg]
  ext i; simp only [Pi.add_apply, Pi.zero_apply]; rw [add_comm (v i), CharTwo.add_self_eq_zero]

private lemma sp6_involution_symm_matrix {g : GLSymplecticFin 3 (ZMod 2)} (hg : g ^ 2 = 1) :
    let r := Module.finrank (ZMod 2) (LinearMap.range (sp6DispLin g))
    ∃ (w : Fin r → Fin 6 → ZMod 2) (S : Matrix (Fin r) (Fin r) (ZMod 2)),
      LinearIndependent (ZMod 2) w ∧ (∀ i j, sp6F2Bilin (w i) (w j) = 0) ∧ Sᵀ = S ∧
      (∀ c : Fin r → ZMod 2, S *ᵥ c = 0 → c = 0) ∧
      ∀ v, sp6DispLin g v = ∑ i : Fin r, ∑ j : Fin r, (S i j * sp6F2Bilin v (w j)) • w i := by
  intro r
  set W := LinearMap.range (sp6DispLin g)
  have hWiso : PaperLib.LinearMap.BilinForm.IsIsotropic sp6F2Bilin W :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_le.mpr
      (sp6_involution_ker_eq_orthogonal hg ▸ by
        rintro _ ⟨v, rfl⟩; exact sp6_involution_disp_sq_zero hg v)
  let e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq _ W (by simp [r, W])
  let w : Fin r → Fin 6 → ZMod 2 := fun i ↦ (e (Pi.single i 1) : Fin 6 → ZMod 2)
  have hvec_decomp : ∀ c : Fin r → ZMod 2, c = ∑ i : Fin r, c i • Pi.single i 1 := fun c ↦ by
    ext k; simp [Pi.single_apply]
  have hrepr : ∀ (x : Fin 6 → ZMod 2) (hx : x ∈ W), x = ∑ i : Fin r, (e.symm ⟨x, hx⟩ i) • w i :=
    fun x hx ↦ by
      have h1 : x = (e (e.symm ⟨x, hx⟩) : Fin 6 → ZMod 2) :=
        (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm
      conv_lhs => rw [h1, hvec_decomp (e.symm ⟨x, hx⟩), map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [w]
  have hw_li : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : e c = 0 := Subtype.ext (by
      rw [hvec_decomp c, map_sum, Submodule.coe_sum]; simpa [w] using hc)
    exact fun i ↦ congrFun (e.injective (by simpa using h0)) i
  have hw_iso : ∀ i j, sp6F2Bilin (w i) (w j) = 0 := fun i j ↦
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp hWiso _ (e (Pi.single i 1)).2 _
      (e (Pi.single j 1)).2
  let Ψ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v j ↦ sp6F2Bilin v (w j), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  have hkerΨ : LinearMap.ker Ψ = sp6F2Bilin.orthogonal W := by
    ext v; simp only [Ψ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.zero_apply, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hv x hx ↦ ?_, fun hv i ↦ by rw [sp6F2Bilin_comm]; exact hv _ (e (Pi.single i 1)).2⟩
    rw [hrepr x hx, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [sp6F2Bilin_comm, hv i]
  have hsurjΨ : Function.Surjective Ψ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hkerΨ, finrank_orthogonal_sp6] at hrn
    have hle6 : Module.finrank (ZMod 2) W ≤ 6 :=
      (Submodule.finrank_le W).trans_eq (by simp)
    have hdim : Module.finrank (ZMod 2) (LinearMap.range Ψ) =
        Module.finrank (ZMod 2) (Fin r → ZMod 2) := by
      have hrW : r = Module.finrank (ZMod 2) W := rfl
      rw [Module.finrank_fin_fun]; simp only [Module.finrank_fin_fun] at hrn; omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose u hu using fun i : Fin r ↦ hsurjΨ (Pi.single i 1)
  have huw : ∀ i j, sp6F2Bilin (u i) (w j) = if j = i then 1 else 0 := fun i j ↦ by
    simpa [Ψ, Pi.single_apply] using congrFun (hu i) j
  let S : Matrix (Fin r) (Fin r) (ZMod 2) :=
    Matrix.of fun i j ↦ sp6F2Bilin (u i) (sp6DispLin g (u j))
  have hST : Sᵀ = S := by
    ext i j; simp only [S, Matrix.transpose_apply, Matrix.of_apply]
    rw [sp6F2Bilin_comm, ← sp6_involution_disp_symm hg]
  have hcoord : ∀ x ∈ W, x = ∑ i : Fin r, sp6F2Bilin (u i) x • w i := fun x hx ↦ by
    conv_lhs => rw [hrepr x hx]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • w i) ?_
    conv_rhs => rw [hrepr x hx]
    simp [map_sum, map_smul, huw]
  have hdisp : ∀ v, sp6DispLin g v =
      ∑ i : Fin r, ∑ j : Fin r, (S i j * sp6F2Bilin v (w j)) • w i := fun v ↦ by
    have hv' : v + ∑ j : Fin r, sp6F2Bilin v (w j) • u j ∈ LinearMap.ker (sp6DispLin g) := by
      rw [sp6_involution_ker_eq_orthogonal hg, ← hkerΨ, LinearMap.mem_ker]
      ext k; simp [Ψ, map_add, map_sum, map_smul, huw, CharTwo.add_self_eq_zero]
    rw [LinearMap.mem_ker, map_add, map_sum] at hv'
    have hNv : sp6DispLin g v = ∑ j : Fin r, sp6F2Bilin v (w j) • sp6DispLin g (u j) :=
      zmod2_vec_eq_of_add_eq_zero (by simpa only [map_smul] using hv')
    rw [hcoord (sp6DispLin g v) ⟨v, rfl⟩]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hNv, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hSinj : ∀ c : Fin r → ZMod 2, S *ᵥ c = 0 → c = 0 := fun c hc ↦ by
    let x : Fin 6 → ZMod 2 := ∑ j : Fin r, c j • u j
    have hx_ker : sp6DispLin g x = 0 := by
      rw [hdisp x]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsum : ∑ j : Fin r, (S i j * sp6F2Bilin x (w j)) • w i = ((S *ᵥ c) i) • w i := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [x, map_sum, map_smul, huw]
      rw [hsum, hc, Pi.zero_apply, zero_smul]
    have hx_orth : Ψ x = 0 := by
      rw [← LinearMap.mem_ker, hkerΨ, ← sp6_involution_ker_eq_orthogonal hg]; exact hx_ker
    ext k; simpa [Ψ, x, map_sum, map_smul, huw] using congrFun hx_orth k
  exact ⟨w, S, hw_li, hw_iso, hST, hSinj, hdisp⟩

private lemma sp6_isConj_of_isotropic_basis_disp {r : ℕ} {g₁ g₂ : GLSymplecticFin 3 (ZMod 2)}
    {w₁ w₂ : Fin r → Fin 6 → ZMod 2} {S : Matrix (Fin r) (Fin r) (ZMod 2)}
    (hli₁ : LinearIndependent (ZMod 2) w₁) (hli₂ : LinearIndependent (ZMod 2) w₂)
    (hiso₁ : ∀ i j, sp6F2Bilin (w₁ i) (w₁ j) = 0) (hiso₂ : ∀ i j, sp6F2Bilin (w₂ i) (w₂ j) = 0)
    (h1 : ∀ v, sp6DispLin g₁ v = ∑ i, ∑ j, (S i j * sp6F2Bilin v (w₁ j)) • w₁ i)
    (h2 : ∀ v, sp6DispLin g₂ v = ∑ i, ∑ j, (S i j * sp6F2Bilin v (w₂ j)) • w₂ i) :
    IsConj g₁ g₂ := by
  obtain ⟨h, hhw⟩ := exists_sp6_map_isotropic_family hli₁ hli₂ hiso₁ hiso₂
  have hsemi : h * g₁ = g₂ * h := by
    refine Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun k ↦ ?_))
    change (sp6Mat h * sp6Mat g₁) *ᵥ Pi.single k 1 = (sp6Mat g₂ * sp6Mat h) *ᵥ Pi.single k 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdisp : sp6Mat h *ᵥ sp6DispLin g₁ (Pi.single k 1) =
        sp6DispLin g₂ (sp6Mat h *ᵥ Pi.single k 1) := by
      rw [h1, h2, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mulVec_smul, hhw i, ← sp6F2Bilin_map h, hhw j]
    rw [sp6DispLin_apply, sp6DispLin_apply, Matrix.mulVec_add] at hdisp
    simpa [zmod2_vec_add_cancel] using congrArg (· + sp6Mat h *ᵥ Pi.single k 1) hdisp
  exact isConj_iff.mpr ⟨h, mul_inv_eq_of_eq_mul hsemi⟩

private lemma sp6_isConj_class2C_of_basis {g : GLSymplecticFin 3 (ZMod 2)}
    {u : Fin 2 → Fin 6 → ZMod 2} (hli : LinearIndependent (ZMod 2) u)
    (hiso : ∀ i j, sp6F2Bilin (u i) (u j) = 0)
    (hdisp : ∀ v, sp6DispLin g v = sp6F2Bilin v (u 0) • u 0 + sp6F2Bilin v (u 1) • u 1) :
    IsConj g sp6F2Class2CRep := by
  let e01 : Fin 2 → Fin 6 → ZMod 2 := ![Pi.single 0 1, Pi.single 1 1]
  have he01_li : LinearIndependent (ZMod 2) e01 := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, e01, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases i <;> assumption
  exact sp6_isConj_of_isotropic_basis_disp (S := (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
    hli he01_li hiso
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rw [sp6F2Bilin_apply_explicit] <;> simp [e01])
    (fun v ↦ by rw [hdisp]; simp [Fin.sum_univ_two])
    (fun v ↦ by rw [sp6DispLin_class2C]; simp [Fin.sum_univ_two, e01])

private def mat3 (a b c d e f g h k : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 1, 0 => d | 1, 1 => e | 1, 2 => f
    | 2, 0 => g | 2, 1 => h | 2, 2 => k

private lemma mat3_inj_of_left_inv {Q Qinv : Matrix (Fin 3) (Fin 3) (ZMod 2)} (h : Qinv * Q = 1) :
    ∀ x : Fin 3 → ZMod 2, Q *ᵥ x = 0 → x = 0 := fun x hx ↦ by
  have := congrArg (Qinv *ᵥ ·) hx
  rwa [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma exists_symm_three_factor (S : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hST : Sᵀ = S)
    (hSinj : ∀ c : Fin 3 → ZMod 2, S *ᵥ c = 0 → c = 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (∀ c : Fin 3 → ZMod 2, P *ᵥ c = 0 → c = 0) ∧ Pᵀ * P = S := by
  have hS : ∀ i j, S i j = S j i := fun i j ↦ congrFun (congrFun hST j) i
  have hdiag : ∃ k : Fin 3, S k k = 1 := by
    by_contra h; push Not at h
    have hd : ∀ k : Fin 3, S k k = 0 := fun k ↦ (zmod_two_eq_zero_or_one _).resolve_right (h k)
    have hz := hSinj ![S 1 2, S 0 2, S 0 1] (by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd, hS 1 0,
        hS 2 0, hS 2 1, mul_comm, CharTwo.add_self_eq_zero])
    have hz1 : S 0 2 = 0 := by simpa using congrFun hz 1
    have hz2 : S 0 1 = 0 := by simpa using congrFun hz 2
    exact one_ne_zero (congrFun (hSinj ![1, 0, 0] (by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd 0,
        hz1, hz2, hS 1 0, hS 2 0])) 0)
  have hcase0 : ∀ T : Matrix (Fin 3) (Fin 3) (ZMod 2), Tᵀ = T →
      (∀ c, T *ᵥ c = 0 → c = 0) → T 0 0 = 1 →
      ∃ P : Matrix (Fin 3) (Fin 3) (ZMod 2), (∀ c, P *ᵥ c = 0 → c = 0) ∧ Pᵀ * P = T := by
    intro T hTT hTinj hT00
    have hT : ∀ i j, T i j = T j i := fun i j ↦ congrFun (congrFun hTT j) i
    let L := mat3 1 (T 0 1) (T 0 2) 0 1 0 0 0 1
    have hLsq : L * L = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, mat3, Matrix.mul_apply, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    have hLT : Lᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hLsq, Matrix.transpose_one]
    have hLinj := mat3_inj_of_left_inv hLsq
    let U := Lᵀ * T * L
    have hUinj : ∀ x, U *ᵥ x = 0 → x = 0 := fun x hx ↦ hLinj x (hTinj _ (mat3_inj_of_left_inv hLT _
      (by simpa [U, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using hx)))
    have hU00 : U 0 0 = 1 := by simp [U, L, mat3, Matrix.mul_apply, Fin.sum_univ_three, hT00]
    have hU01 : U 0 1 = 0 := by
      simp [U, L, mat3, Matrix.mul_apply, Fin.sum_univ_three, hT00, CharTwo.add_self_eq_zero]
    have hU02 : U 0 2 = 0 := by
      simp [U, L, mat3, Matrix.mul_apply, Fin.sum_univ_three, hT00, CharTwo.add_self_eq_zero]
    have hU10 : U 1 0 = 0 := by
      simp [U, L, mat3, Matrix.mul_apply, Fin.sum_univ_three, hT00, hT 1 0,
        CharTwo.add_self_eq_zero]
    have hU20 : U 2 0 = 0 := by
      simp [U, L, mat3, Matrix.mul_apply, Fin.sum_univ_three, hT00, hT 2 0,
        CharTwo.add_self_eq_zero]
    have hU12 : U 1 2 = U 2 1 :=
      congrFun (congrFun (by simp [U, Matrix.transpose_mul, hTT, Matrix.mul_assoc] : Uᵀ = U) 2) 1
    have hfactU : ∃ Q : Matrix (Fin 3) (Fin 3) (ZMod 2),
        (∀ x, Q *ᵥ x = 0 → x = 0) ∧ Qᵀ * Q = U := by
      rcases zmod_two_eq_zero_or_one (U 1 1) with h11 | h11 <;>
        rcases zmod_two_eq_zero_or_one (U 1 2) with h12 | h12 <;>
        rcases zmod_two_eq_zero_or_one (U 2 2) with h22 | h22
      · exfalso; exact one_ne_zero (congrFun (hUinj ![0, 1, 0] (by ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hU01, h11, ← hU12, h12])) 1)
      · exfalso; exact one_ne_zero (congrFun (hUinj ![0, 1, 0] (by ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hU01, h11, ← hU12, h12])) 1)
      · exact ⟨mat3 1 1 1 1 1 0 1 0 1, mat3_inj_of_left_inv (Qinv := mat3 1 1 1 1 0 1 1 1 0)
          (by ext i j; fin_cases i <;> fin_cases j <;> decide), by ext i j; fin_cases i <;>
          fin_cases j <;> simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, hU00, hU01, hU02,
            hU10, hU20, h11, h12, h22, ← hU12, CharTwo.add_self_eq_zero]⟩
      · exact ⟨mat3 1 0 0 0 1 1 0 1 0, mat3_inj_of_left_inv (Qinv := mat3 1 0 0 0 0 1 0 1 1)
          (by ext i j; fin_cases i <;> fin_cases j <;> decide), by ext i j; fin_cases i <;>
          fin_cases j <;> simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, hU00, hU01, hU02,
            hU10, hU20, h11, h12, h22, ← hU12, CharTwo.add_self_eq_zero]⟩
      · exfalso; exact one_ne_zero (congrFun (hUinj ![0, 0, 1] (by ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hU02, h12, h22])) 2)
      · exact ⟨1, fun x hx ↦ by simpa using hx, by ext i j; fin_cases i <;> fin_cases j <;>
          simp [hU00, hU01, hU02, hU10, hU20, h11, h12, h22, ← hU12]⟩
      · exact ⟨mat3 1 0 0 0 0 1 0 1 1, mat3_inj_of_left_inv (Qinv := mat3 1 0 0 0 1 1 0 1 0)
          (by ext i j; fin_cases i <;> fin_cases j <;> decide), by ext i j; fin_cases i <;>
          fin_cases j <;> simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, hU00, hU01, hU02,
            hU10, hU20, h11, h12, h22, ← hU12, CharTwo.add_self_eq_zero]⟩
      · exfalso; exact one_ne_zero (congrFun (hUinj ![0, 1, 1] (by ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hU01, hU02, h11, h12, h22,
            ← hU12, CharTwo.add_self_eq_zero])) 1)
    obtain ⟨Q, hQinj, hQU⟩ := hfactU
    refine ⟨Q * L, fun x hx ↦ hLinj x (hQinj _ (by rwa [Matrix.mulVec_mulVec])), ?_⟩
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQU]
    simp only [U, Matrix.mul_assoc, hLsq, Matrix.mul_one]
    rw [← Matrix.mul_assoc Lᵀ, hLT, Matrix.one_mul]
  obtain ⟨k, hkk⟩ := hdiag
  let E : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = Equiv.swap (0 : Fin 3) k j then 1 else 0
  have hET : Eᵀ = E := by ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hEsq : E * E = 1 := by ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hEinj := mat3_inj_of_left_inv hEsq
  have hESE00 : (E * S * E) 0 0 = 1 := by
    fin_cases k <;> simpa [E, Matrix.mul_apply, Fin.sum_univ_three, Equiv.swap_apply_def] using hkk
  obtain ⟨P, hPinj, hPE⟩ := hcase0 (E * S * E)
    (by simp [Matrix.transpose_mul, hET, hST, Matrix.mul_assoc])
    (fun x hx ↦ hEinj x (hSinj _ (hEinj _
      (by simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using hx))))
    hESE00
  refine ⟨P * E, fun x hx ↦ hEinj x (hPinj _ (by rwa [Matrix.mulVec_mulVec])), ?_⟩
  rw [Matrix.transpose_mul, hET, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hPE]
  simp only [Matrix.mul_assoc, hEsq, Matrix.mul_one]; rw [← Matrix.mul_assoc, hEsq, Matrix.one_mul]

private lemma zmod2_quad_id1 (a b x y : ZMod 2) :
    b * x + (a * y + b * y) = (a + b) * (x + y) + a * x := by
  revert a b x y; decide

private lemma zmod2_quad_id2 (a b x y : ZMod 2) :
    a * x + b * x + a * y = (a + b) * (x + y) + b * y := by
  revert a b x y; decide

/-- Every involution in $\mathrm{Sp}(6, \mathbb{F}_2)$ is conjugate to one of the four canonical
representatives `sp6F2Class2ARep`, `sp6F2Class2BRep`, `sp6F2Class2CRep`, `sp6F2Class2DRep`. -/
theorem sp6F2_involution_classification (g : GLSymplecticFin 3 (ZMod 2)) (hg : orderOf g = 2) :
    IsConj g sp6F2Class2ARep ∨ IsConj g sp6F2Class2BRep ∨
      IsConj g sp6F2Class2CRep ∨ IsConj g sp6F2Class2DRep := by
  have hg2 : g ^ 2 = 1 := by simpa [hg] using pow_orderOf_eq_one g
  have hgne1 : g ≠ 1 := fun h ↦ by simp [h] at hg
  set r := Module.finrank (ZMod 2) (LinearMap.range (sp6DispLin g))
  obtain ⟨w, S, hw_li, hw_iso, hST, hSinj, hdisp⟩ := sp6_involution_symm_matrix hg2
  change LinearIndependent (ZMod 2) (w : Fin r → _) at hw_li
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hbot : LinearMap.range (sp6DispLin g) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine hgne1 (Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_)))
    have hmem : sp6DispLin g (Pi.single j 1) = 0 := by
      simpa [hbot] using LinearMap.mem_range_self (sp6DispLin g) (Pi.single j 1)
    rw [sp6DispLin_apply] at hmem
    change sp6Mat g *ᵥ Pi.single j 1 = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ Pi.single j 1
    rw [Matrix.one_mulVec]; exact zmod2_vec_eq_of_add_eq_zero hmem
  have hr_le : r ≤ 3 := by
    have hWle : LinearMap.range (sp6DispLin g) ≤
        sp6F2Bilin.orthogonal (LinearMap.range (sp6DispLin g)) := by
      rw [← sp6_involution_ker_eq_orthogonal hg2]
      rintro _ ⟨v, rfl⟩; exact sp6_involution_disp_sq_zero hg2 v
    have hle := Submodule.finrank_mono hWle; rw [finrank_orthogonal_sp6] at hle; omega
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with hr1 | hr2 | hr3
  · left
    let w₀ : Fin 1 → Fin 6 → ZMod 2 := fun i ↦ w (i.cast hr1.symm)
    let e0 : Fin 1 → Fin 6 → ZMod 2 := ![Pi.single 0 1]
    have hS00 : S (Fin.cast hr1.symm 0) (Fin.cast hr1.symm 0) = 1 :=
      (zmod_two_eq_zero_or_one _).resolve_left fun h0 ↦ one_ne_zero (congrFun (hSinj (fun _ ↦ 1) (by
        ext i; have hi : i = Fin.cast hr1.symm 0 := by ext; omega
        rw [hi, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.cast hr1.symm 0)]
        · simp [h0]
        · intro j _ hj; exact absurd (by ext; omega) hj
        · intro h; exact absurd (Finset.mem_univ _) h)) (Fin.cast hr1.symm 0))
    exact sp6_isConj_of_isotropic_basis_disp (S := (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
      (w₁ := w₀) (w₂ := e0) (hw_li.comp (Fin.cast hr1.symm) (Fin.cast_injective _))
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          have h0 := congrFun hc 0; simp [e0] at h0; simpa [Fin.eq_zero i] using h0)
      (fun _ _ ↦ hw_iso _ _) (fun _ _ ↦ by simp [e0, sp6F2Bilin_self])
      (fun v ↦ by
        rw [hdisp v, Finset.sum_eq_single (Fin.cast hr1.symm 0)]
        · rw [Finset.sum_eq_single (Fin.cast hr1.symm 0)]
          · simp [hS00, w₀]
          · intro j _ hj; exact absurd (by ext; omega) hj
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exact absurd (by ext; omega) hi
        · intro h; exact absurd (Finset.mem_univ _) h)
      (fun v ↦ by rw [sp6DispLin_class2A]; simp [e0])
  · let w' : Fin 2 → Fin 6 → ZMod 2 := fun i ↦ w (i.cast hr2.symm)
    let S' : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j ↦ S (i.cast hr2.symm) (j.cast hr2.symm)
    have hw'_li : LinearIndependent (ZMod 2) w' :=
      hw_li.comp (Fin.cast hr2.symm) (Fin.cast_injective _)
    have hw'_iso : ∀ i j, sp6F2Bilin (w' i) (w' j) = 0 := fun _ _ ↦ hw_iso _ _
    have hS'T : S' 0 1 = S' 1 0 :=
      congrFun (congrFun hST (Fin.cast hr2.symm 1)) (Fin.cast hr2.symm 0)
    have hS'inj : ∀ c : Fin 2 → ZMod 2, S' *ᵥ c = 0 → c = 0 := fun c hc ↦ by
      have hz := hSinj (fun k ↦ c (k.cast hr2)) (by
        ext i; have hi := congrFun hc (i.cast hr2)
        rw [Matrix.mulVec, dotProduct] at hi ⊢; rw [← (finCongr hr2.symm).sum_comp]
        simpa [S', finCongr_apply] using hi)
      ext j; simpa using congrFun hz (j.cast hr2.symm)
    have hdisp' : ∀ v, sp6DispLin g v =
        ∑ i : Fin 2, ∑ j : Fin 2, (S' i j * sp6F2Bilin v (w' j)) • w' i := fun v ↦ by
      rw [hdisp v, ← (finCongr hr2.symm).sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← (finCongr hr2.symm).sum_comp]; rfl
    rcases zmod_two_eq_zero_or_one (S' 0 0) with h00 | h00 <;>
      rcases zmod_two_eq_zero_or_one (S' 0 1) with h01 | h01 <;>
      rcases zmod_two_eq_zero_or_one (S' 1 1) with h11 | h11
    · exfalso; exact one_ne_zero (congrFun (hS'inj ![1, 0] (by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, ← hS'T])) 0)
    · exfalso; exact one_ne_zero (congrFun (hS'inj ![1, 0] (by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, ← hS'T])) 0)
    · right; left
      let H2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
      have hS'eq : S' = H2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H2, h00, h01, h11, ← hS'T]
      obtain ⟨wb, hwb_li, hwb_iso, hwb_disp⟩ := exists_basis_sp6F2Class2BImSubspace
      exact sp6_isConj_of_isotropic_basis_disp (S := H2) (w₁ := w') (w₂ := wb)
        hw'_li hwb_li hw'_iso hwb_iso
        (fun v ↦ by rw [hdisp', hS'eq])
        (fun v ↦ by rw [hwb_disp]; simp [H2, Fin.sum_univ_two])
    · right; right; left
      refine sp6_isConj_class2C_of_basis (u := ![w' 0 + w' 1, w' 0]) ?_
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hw'_iso]) (fun v ↦ ?_)
      · rw [Fintype.linearIndependent_iff]; intro c hc i
        have hsum : (c 0 + c 1) • w' 0 + c 0 • w' 1 = 0 := by
          ext k; have hk := congrFun hc k; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
          linear_combination hk
        have hz := Fintype.linearIndependent_iff.mp hw'_li ![c 0 + c 1, c 0]
          (by simpa [Fin.sum_univ_two] using hsum)
        have hc0 : c 0 = 0 := hz 1; have hc1 : c 1 = 0 := by simpa [hc0] using hz 0
        fin_cases i <;> assumption
      · rw [hdisp']; ext k
        simp only [Fin.sum_univ_two, h00, h01, h11, ← hS'T, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_add, zero_mul, one_mul, zero_smul, zero_add,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact zmod2_quad_id1 _ _ _ _
    · exfalso; exact one_ne_zero (congrFun (hS'inj ![0, 1] (by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11, ← hS'T])) 1)
    · right; right; left
      exact sp6_isConj_class2C_of_basis hw'_li hw'_iso fun v ↦ by
        rw [hdisp']; simp [Fin.sum_univ_two, h00, h01, h11, ← hS'T]
    · right; right; left
      refine sp6_isConj_class2C_of_basis (u := ![w' 0 + w' 1, w' 1]) ?_
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hw'_iso]) (fun v ↦ ?_)
      · rw [Fintype.linearIndependent_iff]; intro c hc i
        have hsum : c 0 • w' 0 + (c 0 + c 1) • w' 1 = 0 := by
          ext k; have hk := congrFun hc k; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
          linear_combination hk
        have hz := Fintype.linearIndependent_iff.mp hw'_li ![c 0, c 0 + c 1]
          (by simpa [Fin.sum_univ_two] using hsum)
        have hc0 : c 0 = 0 := hz 0; have hc1 : c 1 = 0 := by simpa [hc0] using hz 1
        fin_cases i <;> assumption
      · rw [hdisp']; ext k
        simp only [Fin.sum_univ_two, h00, h01, h11, ← hS'T, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_add, zero_mul, one_mul, zero_smul, add_zero,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact zmod2_quad_id2 _ _ _ _
    · exfalso; exact one_ne_zero (congrFun (hS'inj ![1, 1] (by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h11, ← hS'T,
          CharTwo.add_self_eq_zero])) 0)
  · right; right; right
    let w' : Fin 3 → Fin 6 → ZMod 2 := fun i ↦ w (i.cast hr3.symm)
    let S' : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j ↦ S (i.cast hr3.symm) (j.cast hr3.symm)
    have hw'_li : LinearIndependent (ZMod 2) w' :=
      hw_li.comp (Fin.cast hr3.symm) (Fin.cast_injective _)
    have hw'_iso : ∀ i j, sp6F2Bilin (w' i) (w' j) = 0 := fun _ _ ↦ hw_iso _ _
    have hS'T : S'ᵀ = S' := by
      ext i j; exact congrFun (congrFun hST (i.cast hr3.symm)) (j.cast hr3.symm)
    have hS'inj : ∀ c : Fin 3 → ZMod 2, S' *ᵥ c = 0 → c = 0 := fun c hc ↦ by
      have hz := hSinj (fun k ↦ c (k.cast hr3)) (by
        ext i; have hi := congrFun hc (i.cast hr3)
        rw [Matrix.mulVec, dotProduct] at hi ⊢; rw [← (finCongr hr3.symm).sum_comp]
        simpa [S', finCongr_apply] using hi)
      ext j; simpa using congrFun hz (j.cast hr3.symm)
    obtain ⟨P, hPinj, hPTP⟩ := exists_symm_three_factor S' hS'T hS'inj
    let u' : Fin 3 → Fin 6 → ZMod 2 := fun k ↦ ∑ i : Fin 3, P k i • w' i
    have hu'_li : LinearIndependent (ZMod 2) u' := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hPTc : Pᵀ *ᵥ c = 0 := funext (Fintype.linearIndependent_iff.mp hw'_li _ (by
        calc ∑ i : Fin 3, (Pᵀ *ᵥ c) i • w' i
            = ∑ k : Fin 3, ∑ i : Fin 3, (c k * P k i) • w' i := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
          _ = 0 := by simpa [u', Finset.smul_sum, smul_smul] using hc))
      have hsurj : Function.Surjective (Matrix.toLin' P) :=
        (LinearMap.injective_iff_surjective (f := Matrix.toLin' P)).mp
          ((injective_iff_map_eq_zero (Matrix.toLin' P)).mpr hPinj)
      intro j; obtain ⟨y, hy⟩ := hsurj (Pi.single j 1)
      have hdot : (Pᵀ *ᵥ c) ⬝ᵥ y = 0 := by rw [hPTc, zero_dotProduct]
      rwa [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
        show P *ᵥ y = Pi.single j 1 from hy, dotProduct_single, mul_one] at hdot
    let e012 : Fin 3 → Fin 6 → ZMod 2 := ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
    exact sp6_isConj_of_isotropic_basis_disp (S := (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)))
      (w₁ := u') (w₂ := e012) hu'_li
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          have h0 : c 0 = 0 := by simpa [Fin.sum_univ_three, e012] using congrFun hc 0
          have h1 : c 1 = 0 := by simpa [Fin.sum_univ_three, e012] using congrFun hc 1
          have h2 : c 2 = 0 := by simpa [Fin.sum_univ_three, e012] using congrFun hc 2
          fin_cases i <;> assumption)
      (fun _ _ ↦ by simp [u', map_sum, map_smul, hw'_iso])
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rw [sp6F2Bilin_apply_explicit] <;> simp [e012])
      (fun v ↦ by
        have hrhs : ∑ i : Fin 3, ∑ j : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j *
            sp6F2Bilin v (u' j)) • u' i = ∑ k : Fin 3, sp6F2Bilin v (u' k) • u' k :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single i
              (fun b _ hb ↦ by simp [Matrix.one_apply_ne (Ne.symm hb)]) (by simp)]
            simp
        rw [hrhs, hdisp v, ← (finCongr hr3.symm).sum_comp]
        have hlhs : ∑ i : Fin 3, ∑ j : Fin r,
            (S (finCongr hr3.symm i) j * sp6F2Bilin v (w j)) • w (finCongr hr3.symm i) =
            ∑ i : Fin 3, ∑ j : Fin 3, (S' i j * sp6F2Bilin v (w' j)) • w' i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← (finCongr hr3.symm).sum_comp]; rfl
        rw [hlhs, ← hPTP]
        calc ∑ i : Fin 3, ∑ j : Fin 3, ((Pᵀ * P) i j * sp6F2Bilin v (w' j)) • w' i
            = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                (P k j * sp6F2Bilin v (w' j) * P k i) • w' i :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
                  Finset.sum_smul]
                exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
          _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
                (P k j * sp6F2Bilin v (w' j) * P k i) • w' i :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                (P k j * sp6F2Bilin v (w' j) * P k i) • w' i := Finset.sum_comm
          _ = ∑ k : Fin 3, sp6F2Bilin v (u' k) • u' k :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [u', map_sum, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul,
                  Finset.sum_mul, Finset.sum_smul])
      (fun v ↦ by rw [sp6DispLin_class2D]; simp [Fin.sum_univ_three, e012, add_assoc])

private abbrev Sp6NonzeroVec := {v : Fin 6 → ZMod 2 // v ≠ 0}

private instance : MulAction (GLSymplecticFin 3 (ZMod 2)) Sp6NonzeroVec where
  smul g v := ⟨sp6Mat g *ᵥ v.1, fun h0 ↦ v.2 (sp6_mulVec_injective g (by simpa using h0))⟩
  one_smul v := Subtype.ext (Matrix.one_mulVec v.1)
  mul_smul g₁ g₂ v := Subtype.ext (Matrix.mulVec_mulVec v.1 (sp6Mat g₁) (sp6Mat g₂)).symm

/-- Exact centralizer order of class-2A involutions:
$|C_{\mathrm{Sp}(6, \mathbb{F}_2)}(\tau_{e_0,1})| = 23040$. -/
theorem natCard_centralizer_sp6F2Class2ARep :
    Nat.card (Subgroup.centralizer ({sp6F2Class2ARep} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      23040 := by
  let v₀ : Sp6NonzeroVec :=
    ⟨Pi.single (0 : Fin 6) (1 : ZMod 2),
      fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)⟩
  have hstab : Subgroup.centralizer ({sp6F2Class2ARep} : Set (GLSymplecticFin 3 (ZMod 2))) =
      MulAction.stabilizer (GLSymplecticFin 3 (ZMod 2)) v₀ := by
    ext g; rw [Subgroup.mem_centralizer_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmat : sp6Mat g * sp6Mat sp6F2Class2ARep = sp6Mat sp6F2Class2ARep * sp6Mat g := by
        simpa only [sp6Mat_mul] using congrArg sp6Mat (h sp6F2Class2ARep rfl).symm
      have h30 : sp6F2Bilin (Pi.single 3 1) (Pi.single 0 1) = 1 := by
        rw [sp6F2Bilin_apply_explicit]; simp
      have himg : sp6Mat g *ᵥ v₀.1 = sp6DispLin sp6F2Class2ARep (sp6Mat g *ᵥ Pi.single 3 1) := by
        have hv0 : v₀.1 = sp6DispLin sp6F2Class2ARep (Pi.single 3 1) := by
          rw [sp6DispLin_class2A, h30, one_smul]
        rw [hv0, sp6DispLin_apply, sp6DispLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hmat]
      rw [sp6DispLin_class2A] at himg
      rcases zmod_two_eq_zero_or_one (sp6F2Bilin (sp6Mat g *ᵥ Pi.single 3 1) (Pi.single 0 1)) with
        hc | hc
      · rw [hc, zero_smul] at himg
        exact absurd (sp6_mulVec_injective g (by simpa using himg)) v₀.2
      · rw [hc, one_smul] at himg; exact Subtype.ext himg
    · rw [Set.mem_singleton_iff.mp hx]
      have hgv : sp6Mat g *ᵥ Pi.single 0 1 = Pi.single 0 1 := congrArg Subtype.val h
      refine (Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_))).symm
      change (sp6Mat g * sp6Mat sp6F2Class2ARep) *ᵥ Pi.single j 1 =
        (sp6Mat sp6F2Class2ARep * sp6Mat g) *ᵥ Pi.single j 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sp6F2Class2ARep_def,
        sp6Mat_mulVec_transvection, sp6Mat_mulVec_transvection, Matrix.mulVec_add,
        Matrix.mulVec_smul, hgv, ← sp6F2Bilin_map g, hgv]
  have htrans : ∀ v : Sp6NonzeroVec, ∃ g : GLSymplecticFin 3 (ZMod 2), g • v₀ = v := fun v ↦ by
    obtain ⟨g, hg⟩ := exists_sp6_map_isotropic_family (r := 1) (w₁ := ![v₀.1]) (w₂ := ![v.1])
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0
          · simpa [Fin.eq_zero i] using h0
          · simp [h0, v₀.2] at hc)
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0
          · simpa [Fin.eq_zero i] using h0
          · simp [h0, v.2] at hc)
      (fun _ _ ↦ by simp [sp6F2Bilin_self]) (fun _ _ ↦ by simp [sp6F2Bilin_self])
    exact ⟨g, Subtype.ext (hg 0)⟩
  have hVnz : Nat.card Sp6NonzeroVec = 63 := by
    have h := natCard_nonzero_mem_submodule ⊤
    rw [finrank_top, show Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 by simp] at h
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun u ↦
      (and_iff_right (Submodule.mem_top (x := u))).symm)).trans (by rw [h]; norm_num)
  have hos := sp6_orbit_stabilizer_card v₀ htrans
  rw [hVnz, ← hstab] at hos; omega

private abbrev Sp6PointedPlane :=
  {p : IsotropicPlaneSp6 × (Fin 6 → ZMod 2) // p.2 ∈ p.1.1 ∧ p.2 ≠ 0}

private instance : MulAction (GLSymplecticFin 3 (ZMod 2)) Sp6PointedPlane where
  smul g p := ⟨(g • p.1.1, sp6Mat g *ᵥ p.1.2), ⟨p.1.2, p.2.1, rfl⟩,
    fun h0 ↦ p.2.2 (sp6_mulVec_injective g (by simpa using h0))⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ _) (Matrix.one_mulVec p.1.2))
  mul_smul g₁ g₂ p := Subtype.ext (Prod.ext (mul_smul _ _ _) (Matrix.mulVec_mulVec p.1.2 _ _).symm)

/-- Exact centralizer order of class-2C involutions:
$|C_{\mathrm{Sp}(6, \mathbb{F}_2)}(g_{2C})| = 1536$. -/
theorem natCard_centralizer_sp6F2Class2CRep :
    Nat.card (Subgroup.centralizer ({sp6F2Class2CRep} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      1536 := by
  classical
  let e0 : Fin 6 → ZMod 2 := Pi.single 0 1
  let e1 : Fin 6 → ZMod 2 := Pi.single 1 1
  have he0_ne : e0 ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [e0] using congrFun h 0)
  have he1_ne : e1 ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [e1] using congrFun h 1)
  have he01_ne : e0 ≠ e1 :=
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [e0, e1] using congrFun h 0)
  have he01_B : sp6F2Bilin e0 e1 = 0 := by rw [sp6F2Bilin_apply_explicit]; simp [e0, e1]
  let Wc : IsotropicPlaneSp6 :=
    ⟨Submodule.span (ZMod 2) ({e0, e1} : Set (Fin 6 → ZMod 2)),
      span_pair_of_isotropic_pair he0_ne he1_ne he01_ne he01_B⟩
  have hrange2C : LinearMap.range (sp6DispLin sp6F2Class2CRep) = Wc.1 := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩; rw [sp6DispLin_class2C]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e0])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e1])))
    · rintro x (rfl | rfl)
      · exact ⟨Pi.single 3 1, by rw [sp6DispLin_class2C, sp6F2Bilin_apply_explicit,
          sp6F2Bilin_apply_explicit]; simp [e0]⟩
      · exact ⟨Pi.single 4 1, by rw [sp6DispLin_class2C, sp6F2Bilin_apply_explicit,
          sp6F2Bilin_apply_explicit]; simp [e1]⟩
  let z₀ : Fin 6 → ZMod 2 := e0 + e1
  let p₀ : Sp6PointedPlane := ⟨(Wc, z₀),
    Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)),
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [z₀, e0, e1] using congrFun h 0)⟩
  have hdiag2C : ∀ v, sp6F2Bilin v (sp6DispLin sp6F2Class2CRep v) = sp6F2Bilin v z₀ := fun v ↦ by
    have hsq : ∀ x : ZMod 2, x * x = x := fun x ↦ by
      rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp
    rw [sp6DispLin_class2C, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hsq, hsq,
      map_add]
  have hstab : Subgroup.centralizer ({sp6F2Class2CRep} : Set (GLSymplecticFin 3 (ZMod 2))) =
      MulAction.stabilizer (GLSymplecticFin 3 (ZMod 2)) p₀ := by
    ext g; rw [Subgroup.mem_centralizer_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmat : sp6Mat g * sp6Mat sp6F2Class2CRep = sp6Mat sp6F2Class2CRep * sp6Mat g := by
        simpa only [sp6Mat_mul] using congrArg sp6Mat (h sp6F2Class2CRep rfl).symm
      have hW : g • Wc = Wc := Subtype.ext (Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨_, hu, rfl⟩; rw [← hrange2C] at hu ⊢; rcases hu with ⟨v, rfl⟩
            exact ⟨sp6Mat g *ᵥ v, by simp only [sp6DispLin_apply, Matrix.mulVecLin_apply,
              Matrix.mulVec_add, Matrix.mulVec_mulVec, hmat]⟩)
        (sp6_map_finrank g Wc.1))
      have hz : sp6Mat g *ᵥ z₀ = z₀ := zmod2_vec_eq_of_add_eq_zero
        ((nondegenerate_stdJFinBilin 3 (ZMod 2)).2 _ fun v ↦ by
          have hgg : sp6Mat g * sp6Mat g⁻¹ = 1 := sp6Mat_mul_inv g
          have hginv : sp6Mat g⁻¹ * sp6Mat g = 1 := sp6Mat_inv_mul g
          have hcd : sp6Mat g *ᵥ sp6DispLin sp6F2Class2CRep (sp6Mat g⁻¹ *ᵥ v) =
              sp6DispLin sp6F2Class2CRep v := by
            rw [sp6DispLin_apply, sp6DispLin_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmat,
              Matrix.mulVec_mulVec, Matrix.mul_assoc, hgg, Matrix.mul_one, Matrix.mulVec_mulVec,
              hgg, Matrix.one_mulVec]
          rw [map_add, ← sp6F2Bilin_map g⁻¹ v (sp6Mat g *ᵥ z₀), Matrix.mulVec_mulVec, hginv,
            Matrix.one_mulVec, ← hdiag2C, ← hdiag2C, ← sp6F2Bilin_map g (sp6Mat g⁻¹ *ᵥ v), hcd,
            Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, CharTwo.add_self_eq_zero])
      exact Subtype.ext (Prod.ext hW hz)
    · rw [Set.mem_singleton_iff.mp hx]
      have hW : Wc.1.map (sp6Mat g).mulVecLin = Wc.1 :=
        congrArg (fun q : Sp6PointedPlane ↦ q.1.1.1) h
      have hz : sp6Mat g *ᵥ z₀ = z₀ := congrArg (fun q : Sp6PointedPlane ↦ q.1.2) h
      have hsum : sp6Mat g *ᵥ e0 + sp6Mat g *ᵥ e1 = e0 + e1 :=
        (Matrix.mulVec_add _ _ _).symm.trans hz
      have he0_mem :
          sp6Mat g *ᵥ e0 ∈ Submodule.span (ZMod 2) ({e0, e1} : Set (Fin 6 → ZMod 2)) := by
        change sp6Mat g *ᵥ e0 ∈ Wc.1; rw [← hW]
        exact ⟨e0, Submodule.subset_span (by simp), rfl⟩
      rcases Submodule.mem_span_pair.mp he0_mem with ⟨a, b, hab⟩
      have hcases : (sp6Mat g *ᵥ e0 = e0 ∧ sp6Mat g *ᵥ e1 = e1) ∨
          (sp6Mat g *ᵥ e0 = e1 ∧ sp6Mat g *ᵥ e1 = e0) := by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl
        · simp only [zero_smul, add_zero] at hab
          exact absurd (sp6_mulVec_injective g (by simpa using hab.symm)) he0_ne
        · simp only [zero_smul, one_smul, zero_add] at hab; right; refine ⟨hab.symm, ?_⟩
          rw [← hab] at hsum
          exact add_right_cancel (by rwa [add_comm (e1 : Fin 6 → ZMod 2)] at hsum)
        · simp only [one_smul, zero_smul, add_zero] at hab; left; refine ⟨hab.symm, ?_⟩
          rw [← hab] at hsum; exact add_left_cancel hsum
        · simp only [one_smul] at hab
          have h0 : e0 = e0 + e1 := sp6_mulVec_injective g (hab.symm.trans hz.symm)
          exact absurd (add_left_cancel (a := e0) (by simpa [add_zero] using h0)) he1_ne.symm
      refine (Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_))).symm
      change (sp6Mat g * sp6Mat sp6F2Class2CRep) *ᵥ Pi.single j 1 =
        (sp6Mat sp6F2Class2CRep * sp6Mat g) *ᵥ Pi.single j 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdisp_eq : sp6Mat g *ᵥ sp6DispLin sp6F2Class2CRep (Pi.single j 1) =
          sp6DispLin sp6F2Class2CRep (sp6Mat g *ᵥ Pi.single j 1) := by
        rw [sp6DispLin_class2C, sp6DispLin_class2C, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, ← sp6F2Bilin_map g _ e0, ← sp6F2Bilin_map g _ e1]
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]
        · rw [h0, h1, add_comm]
      rw [sp6DispLin_apply, sp6DispLin_apply, Matrix.mulVec_add] at hdisp_eq
      simpa [zmod2_vec_add_cancel] using congrArg (· + sp6Mat g *ᵥ Pi.single j 1) hdisp_eq
  have htrans : ∀ p : Sp6PointedPlane, ∃ g : GLSymplecticFin 3 (ZMod 2), g • p₀ = p := by
    intro ⟨⟨W, z⟩, hzW, hz0⟩
    have h2 := natCard_sdiff_submodules (U := W.1)
      (W := Submodule.span (ZMod 2) ({z} : Set (Fin 6 → ZMod 2)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzW))
    rw [W.2.1, finrank_span_singleton hz0] at h2
    obtain ⟨⟨u, huW, huNot⟩⟩ := Nat.card_pos_iff.mp (by rw [h2]; norm_num : 0 < Nat.card _)
    have hu0 : u ≠ 0 := fun h ↦ huNot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl))
    have huz : u ≠ z := fun h ↦ huNot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))
    obtain ⟨g, hg⟩ := exists_sp6_map_isotropic_family (r := 2) (w₁ := ![e0, e1]) (w₂ := ![u, u + z])
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          have h0 := congrFun hc 0; have h1 := congrFun hc 1
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
            Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e0, e1, Pi.single_apply, Fin.isValue,
            ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h0 h1
          fin_cases i <;> assumption)
      (by rw [Fintype.linearIndependent_iff]; intro c hc i
          have hsum : (c 0 + c 1) • u + c 1 • z = 0 := by
            simpa [Fin.sum_univ_two, smul_add, add_smul, add_assoc] using hc
          rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0 <;>
            rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1
          · fin_cases i <;> assumption
          · rw [h0, h1, zero_add, one_smul, one_smul] at hsum
            exact absurd (zmod2_vec_eq_of_add_eq_zero hsum) huz
          · rw [h0, h1, add_zero, one_smul, zero_smul, add_zero] at hsum; exact absurd hsum hu0
          · rw [h0, h1, CharTwo.add_self_eq_zero, zero_smul, zero_add, one_smul] at hsum
            exact absurd hsum hz0)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sp6F2Bilin_self, he01_B, sp6F2Bilin_comm])
      (fun i j ↦ PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp W.2.2 _
        (by fin_cases i <;> [exact huW; exact Submodule.add_mem _ huW hzW]) _
        (by fin_cases j <;> [exact huW; exact Submodule.add_mem _ huW hzW]))
    have hge0 : sp6Mat g *ᵥ e0 = u := hg 0
    have hge1 : sp6Mat g *ᵥ e1 = u + z := hg 1
    refine ⟨g, Subtype.ext (Prod.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
        ((sp6_map_finrank g Wc.1).trans (Wc.2.1.trans W.2.1.symm)))) ?_)⟩
    · rintro _ ⟨x, hx, rfl⟩; rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hge0, hge1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ huW)
        (Submodule.smul_mem _ _ (Submodule.add_mem _ huW hzW))
    · change sp6Mat g *ᵥ (e0 + e1) = z
      rw [Matrix.mulVec_add, hge0, hge1]; ext k
      simp [← add_assoc, CharTwo.add_self_eq_zero]
  have hPair_card : Nat.card Sp6PointedPlane = 945 := by
    have h1 := natCard_eq_mul_of_fiber_card (f := fun p : Sp6PointedPlane ↦ p.1.1) 3 fun W ↦ by
      have h3 := natCard_nonzero_mem_submodule W.1; rw [W.2.1] at h3
      let eqv : {a : Sp6PointedPlane // a.1.1 = W} ≃ {z : Fin 6 → ZMod 2 // z ∈ W.1 ∧ z ≠ 0} :=
        { toFun := fun ⟨⟨⟨_, z⟩, hzW, hz0⟩, hfst⟩ ↦ ⟨z, hfst ▸ hzW, hz0⟩
          invFun := fun ⟨z, hzW, hz0⟩ ↦ ⟨⟨(W, z), hzW, hz0⟩, rfl⟩
          left_inv := fun ⟨⟨⟨W', z⟩, _⟩, hfst⟩ ↦ by subst hfst; rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      exact (Nat.card_congr eqv).trans (by rw [h3]; norm_num)
    rw [h1, Nat.card_eq_fintype_card, card_isotropicPlaneSp6]
  have hos := sp6_orbit_stabilizer_card p₀ htrans
  rw [hPair_card, ← hstab] at hos; omega

private abbrev sp6BlkEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv (m := 3) (n := 3)

private lemma mat_mul_eq_one_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n (ZMod 2)} (h : A * B = 1) : B * A = 1 := by
  have hsurj : Function.Surjective (Matrix.toLin' A) := fun y ↦
    ⟨B *ᵥ y, by change A *ᵥ (B *ᵥ y) = y; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩
  have hinj := (LinearMap.injective_iff_surjective (f := Matrix.toLin' A)).mpr hsurj
  refine Matrix.ext_of_mulVec_single fun j ↦ hinj ?_
  change A *ᵥ ((B * A) *ᵥ Pi.single j 1) = A *ᵥ ((1 : Matrix n n (ZMod 2)) *ᵥ Pi.single j 1)
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.one_mulVec]

private lemma sp6_class2D_blk :
    Matrix.submatrix (sp6Mat sp6F2Class2DRep) sp6BlkEquiv sp6BlkEquiv =
      Matrix.fromBlocks 1 1 0 1 := by
  ext r c
  let ec : Fin 6 → ZMod 2 := Pi.single (sp6BlkEquiv c) 1
  let rhs : Fin 3 ⊕ Fin 3 → ZMod 2 := fun s ↦ match s with
    | Sum.inl i => ec (sp6BlkEquiv (Sum.inr i))
    | Sum.inr _ => 0
  have hdisp : sp6DispLin sp6F2Class2DRep ec (sp6BlkEquiv r) = rhs r := by
    rw [sp6DispLin_class2D]
    have hv0 : sp6F2Bilin ec (Pi.single 0 1) = ec 3 := by rw [sp6F2Bilin_apply_explicit]; simp
    have hv1 : sp6F2Bilin ec (Pi.single 1 1) = ec 4 := by rw [sp6F2Bilin_apply_explicit]; simp
    have hv2 : sp6F2Bilin ec (Pi.single 2 1) = ec 5 := by rw [sp6F2Bilin_apply_explicit]; simp
    rw [hv0, hv1, hv2]; rcases r with i | i <;> fin_cases i <;>
      simp [rhs, sp6BlkEquiv, finSumFinEquiv]
  rw [sp6DispLin_apply, Pi.add_apply, Matrix.mulVec_single] at hdisp
  have h' : sp6Mat sp6F2Class2DRep (sp6BlkEquiv r) (sp6BlkEquiv c) =
      rhs r + ec (sp6BlkEquiv r) := by
    simpa [ec, mul_one, add_assoc, CharTwo.add_self_eq_zero] using
      congrArg (· + ec (sp6BlkEquiv r)) hdisp
  change sp6Mat sp6F2Class2DRep (sp6BlkEquiv r) (sp6BlkEquiv c) = _
  rw [h']; rcases r with i | i <;> rcases c with j | j <;>
    simp [rhs, ec, Matrix.fromBlocks, Pi.single_apply, Matrix.one_apply, eq_comm]

private lemma sp6_J_blk :
    Matrix.submatrix (JFin 3 (ZMod 2)) sp6BlkEquiv sp6BlkEquiv =
      Matrix.fromBlocks 0 1 1 0 := by
  ext r c
  simp only [JFin_eq_submatrix, sp6BlkEquiv, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
    Matrix.submatrix_id_id, Matrix.J]
  rcases r with i | i <;> rcases c with j | j <;> simp [Matrix.fromBlocks, CharTwo.neg_eq]

private lemma centralizer_2D_block_spec (g : GLSymplecticFin 3 (ZMod 2))
    (hg : g ∈ Subgroup.centralizer ({sp6F2Class2DRep} : Set (GLSymplecticFin 3 (ZMod 2)))) :
    let M := Matrix.submatrix (sp6Mat g) sp6BlkEquiv sp6BlkEquiv
    M.toBlocks₂₁ = 0 ∧ M.toBlocks₂₂ = M.toBlocks₁₁ ∧
      M.toBlocks₁₁ᵀ * M.toBlocks₁₁ = 1 ∧
      (M.toBlocks₁₁ᵀ * M.toBlocks₁₂)ᵀ = M.toBlocks₁₁ᵀ * M.toBlocks₁₂ := by
  intro M
  have hmat : sp6Mat g * sp6Mat sp6F2Class2DRep = sp6Mat sp6F2Class2DRep * sp6Mat g := by
    simpa only [sp6Mat_mul] using
      congrArg sp6Mat (Subgroup.mem_centralizer_iff.mp hg sp6F2Class2DRep rfl).symm
  have hMcomm : M * Matrix.fromBlocks 1 1 0 1 = Matrix.fromBlocks 1 1 0 1 * M := by
    rw [← sp6_class2D_blk]
    change (sp6Mat g).submatrix sp6BlkEquiv sp6BlkEquiv *
        (sp6Mat sp6F2Class2DRep).submatrix sp6BlkEquiv sp6BlkEquiv =
      (sp6Mat sp6F2Class2DRep).submatrix sp6BlkEquiv sp6BlkEquiv *
        (sp6Mat g).submatrix sp6BlkEquiv sp6BlkEquiv
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hmat]
  have hsymp : Mᵀ * Matrix.fromBlocks 0 1 1 0 * M = Matrix.fromBlocks 0 1 1 0 := by
    rw [← sp6_J_blk]
    change ((sp6Mat g).submatrix sp6BlkEquiv sp6BlkEquiv)ᵀ *
        (JFin 3 (ZMod 2)).submatrix sp6BlkEquiv sp6BlkEquiv *
        (sp6Mat g).submatrix sp6BlkEquiv sp6BlkEquiv =
      (JFin 3 (ZMod 2)).submatrix sp6BlkEquiv sp6BlkEquiv
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      GLSymplecticFin.mem_iff'.mp g.2]
  generalize M = N at hMcomm hsymp ⊢
  have hC : N.toBlocks₂₁ = 0 := by
    have h1 := congrArg Matrix.toBlocks₁₁ hMcomm; rw [← Matrix.fromBlocks_toBlocks N] at h1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁] at h1
    ext i j
    have hij := congrArg (N.toBlocks₁₁ i j + ·) (congrFun (congrFun h1 i) j)
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using hij.symm
  have hD : N.toBlocks₂₂ = N.toBlocks₁₁ := by
    have h1 := congrArg Matrix.toBlocks₁₂ hMcomm; rw [← Matrix.fromBlocks_toBlocks N] at h1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₂] at h1
    ext i j
    have hij := congrArg (N.toBlocks₁₂ i j + ·) (congrFun (congrFun h1 i) j)
    simp only [Matrix.add_apply] at hij
    have hl : N.toBlocks₁₂ i j + (N.toBlocks₁₁ i j + N.toBlocks₁₂ i j) = N.toBlocks₁₁ i j := by
      rw [add_comm (N.toBlocks₁₁ i j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hr : N.toBlocks₁₂ i j + (N.toBlocks₁₂ i j + N.toBlocks₂₂ i j) = N.toBlocks₂₂ i j := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hl, hr] at hij; exact hij.symm
  have hATA : N.toBlocks₁₁ᵀ * N.toBlocks₁₁ = 1 := by
    have h1 := congrArg Matrix.toBlocks₁₂ hsymp; rw [← Matrix.fromBlocks_toBlocks N, hC, hD] at h1
    simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] using h1
  have hST : (N.toBlocks₁₁ᵀ * N.toBlocks₁₂)ᵀ = N.toBlocks₁₁ᵀ * N.toBlocks₁₂ := by
    have h1 := congrArg Matrix.toBlocks₂₂ hsymp; rw [← Matrix.fromBlocks_toBlocks N, hC, hD] at h1
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.toBlocks_fromBlocks₂₂] at h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    exact (CharTwo.add_eq_zero.mp hij).symm
  exact ⟨hC, hD, hATA, hST⟩

/-- Exact centralizer order of class-2D involutions:
$|C_{\mathrm{Sp}(6, \mathbb{F}_2)}(g_{2D})| = 384$. -/
theorem natCard_centralizer_sp6F2Class2DRep :
    Nat.card (Subgroup.centralizer ({sp6F2Class2DRep} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      384 := by
  let Orth3 := {A : Matrix (Fin 3) (Fin 3) (ZMod 2) // Aᵀ * A = 1}
  let Sym3 := {S : Matrix (Fin 3) (Fin 3) (ZMod 2) // Sᵀ = S}
  have hOrth_card : Nat.card Orth3 = 6 := by
    have hperm : ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), Aᵀ * A = 1 ↔
        ∃ σ : Equiv.Perm (Fin 3), A = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := fun A ↦ by
      refine ⟨fun hATA ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
      · have hsq : ∀ x : ZMod 2, x * x = x := fun x ↦ by
          rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp
        have hcol_sum : ∀ j, ∑ i : Fin 3, A i j = 1 := fun j ↦ by
          simpa [Matrix.mul_apply, Matrix.transpose_apply, hsq] using congrFun (congrFun hATA j) j
        have hcol_ex : ∀ j, ∃ i, ∀ r, A r j = if r = i then 1 else 0 := fun j ↦ by
          rcases zmod_two_eq_zero_or_one (A 0 j) with h0 | h0 <;>
            rcases zmod_two_eq_zero_or_one (A 1 j) with h1 | h1 <;>
            rcases zmod_two_eq_zero_or_one (A 2 j) with h2 | h2
          · exfalso; have h := hcol_sum j; simp [Fin.sum_univ_three, h0, h1, h2] at h
          · exact ⟨2, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
          · exact ⟨1, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
          · exfalso; have h := hcol_sum j
            simp [Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] at h
          · exact ⟨0, fun r ↦ by fin_cases r <;> simp [h0, h1, h2]⟩
          · exfalso; have h := hcol_sum j
            simp [Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] at h
          · exfalso; have h := hcol_sum j
            simp [Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] at h
          · exfalso
            let k : Fin 3 := if j = 0 then 1 else 0
            have hkj : j ≠ k := by fin_cases j <;> decide
            have h0' := congrFun (congrFun hATA j) k
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
              Matrix.one_apply_ne hkj, h0, h1, h2, one_mul] at h0'
            have hsk := hcol_sum k; simp only [Fin.sum_univ_three] at hsk
            exact one_ne_zero (hsk.symm.trans h0')
        choose f hf using hcol_ex
        have hfinj : Function.Injective f := fun j₁ j₂ heq ↦ by
          by_contra hne
          have h0 := congrFun (congrFun hATA j₁) j₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne,
            hf, heq] at h0
          rw [Finset.sum_eq_single (f j₂)] at h0
          · simp at h0
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
          by ext i j; exact hf j i⟩
      · subst hσ; ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ i)]
        · simp [σ.injective.eq_iff]
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
    have heq := Nat.card_congr (Equiv.ofBijective
      (fun σ : Equiv.Perm (Fin 3) ↦
        (⟨Matrix.of fun i j ↦ if i = σ j then 1 else 0, (hperm _).mpr ⟨σ, rfl⟩⟩ : Orth3))
      ⟨fun σ₁ σ₂ h ↦ Equiv.ext fun j ↦ by
          have h1 := congrFun (congrFun (congrArg Subtype.val h) (σ₁ j)) j
          simp only [Matrix.of_apply, ↓reduceIte] at h1
          by_contra hne; simp [hne] at h1,
        fun ⟨A, hA⟩ ↦ by obtain ⟨σ, hσ⟩ := (hperm A).mp hA; exact ⟨σ, Subtype.ext hσ.symm⟩⟩).symm
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hSym_card : Nat.card Sym3 = 64 := by
    have heq : Nat.card Sym3 = Nat.card (Fin 6 → ZMod 2) := Nat.card_congr
      { toFun := fun ⟨S, _⟩ ↦ ![S 0 0, S 0 1, S 0 2, S 1 1, S 1 2, S 2 2]
        invFun := fun v ↦ ⟨Matrix.of fun i j ↦ match i, j with
          | 0, 0 => v 0 | 0, 1 => v 1 | 0, 2 => v 2 | 1, 0 => v 1 | 1, 1 => v 3 | 1, 2 => v 4
          | 2, 0 => v 2 | 2, 1 => v 4 | 2, 2 => v 5,
          by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
        left_inv := fun ⟨S, hST⟩ ↦ Subtype.ext (by
          have hS : ∀ i j, S i j = S j i := fun i j ↦ congrFun (congrFun hST j) i
          ext i j; fin_cases i <;> fin_cases j <;> simp [hS 1 0, hS 2 0, hS 2 1])
        right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hbij :
      Nat.card (Subgroup.centralizer ({sp6F2Class2DRep} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      Nat.card (Orth3 × Sym3) := Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦
        let M := Matrix.submatrix (sp6Mat g) sp6BlkEquiv sp6BlkEquiv
        let h := centralizer_2D_block_spec g hg
        (⟨M.toBlocks₁₁, h.2.2.1⟩, ⟨M.toBlocks₁₁ᵀ * M.toBlocks₁₂, h.2.2.2⟩)
      invFun := fun ⟨⟨A, hATA⟩, ⟨S, hST⟩⟩ ↦
        let Mblk : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) :=
          Matrix.fromBlocks A (A * S) 0 A
        let Minvblk : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) :=
          Matrix.fromBlocks Aᵀ (S * Aᵀ) 0 Aᵀ
        let M := Matrix.submatrix Mblk sp6BlkEquiv.symm sp6BlkEquiv.symm
        let Minv := Matrix.submatrix Minvblk sp6BlkEquiv.symm sp6BlkEquiv.symm
        have hAAT : A * Aᵀ = 1 := mat_mul_eq_one_comm hATA
        have hMM : M * Minv = 1 := by
          have h1 : Mblk * Minvblk = 1 := by
            simp only [Mblk, Minvblk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
              add_zero, zero_add, hAAT, Matrix.mul_assoc]
            rw [show A * (S * Aᵀ) + A * (S * Aᵀ) = 0 by ext i j; simp [CharTwo.add_self_eq_zero]]
            exact Matrix.fromBlocks_one
          change Mblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm *
              Minvblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm = 1
          rw [Matrix.submatrix_mul_equiv, h1]; ext i j; simp [Matrix.one_apply]
        have hsymp : Mᵀ * JFin 3 (ZMod 2) * M = JFin 3 (ZMod 2) := by
          have hJ : JFin 3 (ZMod 2) =
              Matrix.submatrix (Matrix.fromBlocks 0 1 1 0) sp6BlkEquiv.symm sp6BlkEquiv.symm := by
            rw [← sp6_J_blk]; ext i j; simp
          rw [hJ]
          change (Mblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm)ᵀ *
              (Matrix.fromBlocks 0 1 1 0).submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm *
              Mblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm =
            (Matrix.fromBlocks 0 1 1 0).submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm
          rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
          congr 1
          simp only [Mblk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
            Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
            add_zero, zero_add, hATA]
          rw [show Aᵀ * (A * S) + (A * S)ᵀ * A = 0 by
            rw [Matrix.transpose_mul, hST, ← Matrix.mul_assoc Aᵀ, hATA,
              Matrix.one_mul, Matrix.mul_assoc S, hATA, Matrix.mul_one]
            ext i j; simp [CharTwo.add_self_eq_zero]]
        ⟨⟨Units.mk M Minv hMM (mat_mul_eq_one_comm hMM), GLSymplecticFin.mem_iff'.mpr hsymp⟩,
          Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
            rw [Set.mem_singleton_iff.mp hx]; refine (Subtype.ext (Units.ext ?_)).symm
            change M * sp6Mat sp6F2Class2DRep = sp6Mat sp6F2Class2DRep * M
            have hD' : sp6Mat sp6F2Class2DRep =
                Matrix.submatrix (Matrix.fromBlocks 1 1 0 1) sp6BlkEquiv.symm sp6BlkEquiv.symm := by
              rw [← sp6_class2D_blk]; ext i j; simp
            rw [hD']
            change Mblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm *
                (Matrix.fromBlocks 1 1 0 1).submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm =
              (Matrix.fromBlocks 1 1 0 1).submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm *
                Mblk.submatrix sp6BlkEquiv.symm sp6BlkEquiv.symm
            rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
            congr 1; simp [Mblk, Matrix.fromBlocks_multiply, add_comm]⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        refine Subtype.ext (Subtype.ext (Units.ext ?_))
        change Matrix.submatrix _ sp6BlkEquiv.symm sp6BlkEquiv.symm = sp6Mat g
        let M := Matrix.submatrix (sp6Mat g) sp6BlkEquiv sp6BlkEquiv
        obtain ⟨hC, hD, hATA, _⟩ := centralizer_2D_block_spec g hg
        have hM_eq : Matrix.fromBlocks M.toBlocks₁₁ (M.toBlocks₁₁ * (M.toBlocks₁₁ᵀ * M.toBlocks₁₂))
            0 M.toBlocks₁₁ = M := by
          have h12 : M.toBlocks₁₁ * (M.toBlocks₁₁ᵀ * M.toBlocks₁₂) = M.toBlocks₁₂ := by
            rw [← Matrix.mul_assoc, mat_mul_eq_one_comm hATA, Matrix.one_mul]
          rw [h12, ← hC]; nth_rw 2 [← hD]; exact Matrix.fromBlocks_toBlocks M
        rw [hM_eq]; ext i j; simp [M]
      right_inv := fun ⟨⟨A, hATA⟩, ⟨S, _⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext (by
            change (Matrix.submatrix (Matrix.submatrix (Matrix.fromBlocks A (A * S) 0 A)
              sp6BlkEquiv.symm sp6BlkEquiv.symm) sp6BlkEquiv sp6BlkEquiv).toBlocks₁₁ = A
            ext i j; simp [Matrix.toBlocks₁₁]))
          (Subtype.ext ?_)
        have hA : (Matrix.submatrix (Matrix.submatrix (Matrix.fromBlocks A (A * S) 0 A)
            sp6BlkEquiv.symm sp6BlkEquiv.symm) sp6BlkEquiv sp6BlkEquiv).toBlocks₁₁ = A := by
          ext i j; simp [Matrix.toBlocks₁₁]
        have hB : (Matrix.submatrix (Matrix.submatrix (Matrix.fromBlocks A (A * S) 0 A)
            sp6BlkEquiv.symm sp6BlkEquiv.symm) sp6BlkEquiv sp6BlkEquiv).toBlocks₁₂ = A * S := by
          ext i j; simp [Matrix.toBlocks₁₂]
        change (Matrix.submatrix (Matrix.submatrix (Matrix.fromBlocks A (A * S) 0 A)
            sp6BlkEquiv.symm sp6BlkEquiv.symm) sp6BlkEquiv sp6BlkEquiv).toBlocks₁₁ᵀ *
          (Matrix.submatrix (Matrix.submatrix (Matrix.fromBlocks A (A * S) 0 A)
            sp6BlkEquiv.symm sp6BlkEquiv.symm) sp6BlkEquiv sp6BlkEquiv).toBlocks₁₂ = S
        rw [hA, hB, ← Matrix.mul_assoc, hATA, Matrix.one_mul] }
  rw [hbij, Nat.card_prod, hOrth_card, hSym_card]

/-- Conjugacy preserves the cardinality of the centralizer. -/
theorem natCard_centralizer_eq_of_isConj {g₁ g₂ : GLSymplecticFin 3 (ZMod 2)} (h : IsConj g₁ g₂) :
    Nat.card (Subgroup.centralizer ({g₁} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      Nat.card (Subgroup.centralizer ({g₂} : Set (GLSymplecticFin 3 (ZMod 2)))) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨c * x * c⁻¹, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        have hx' : g₁ * x = x * g₁ := Subgroup.mem_centralizer_iff.mp hx g₁ rfl
        calc c * g₁ * c⁻¹ * (c * x * c⁻¹) = c * (g₁ * x) * c⁻¹ := by group
          _ = c * (x * g₁) * c⁻¹ := by rw [hx']
          _ = c * x * c⁻¹ * (c * g₁ * c⁻¹) := by group⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨c⁻¹ * y * c, Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        have hy' : c * g₁ * c⁻¹ * y = y * (c * g₁ * c⁻¹) :=
          Subgroup.mem_centralizer_iff.mp hy (c * g₁ * c⁻¹) rfl
        calc g₁ * (c⁻¹ * y * c) = c⁻¹ * (c * g₁ * c⁻¹ * y) * c := by group
          _ = c⁻¹ * (y * (c * g₁ * c⁻¹)) * c := by rw [hy']
          _ = c⁻¹ * y * c * g₁ := by group⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }

/-- **Characterization of class 2B in $\mathrm{Sp}(6, \mathbb{F}_2)$**: an element
$g \in \mathrm{Sp}(6, \mathbb{F}_2)$ is conjugate to `TauCeti.sp6F2Class2BRep` if and only if
$g$ has order $2$ and centralizer order $4608$. -/
theorem isConj_sp6F2Class2BRep_iff_centralizer_card (g : GLSymplecticFin 3 (ZMod 2)) :
    IsConj g sp6F2Class2BRep ↔
      orderOf g = 2 ∧
        Nat.card (Subgroup.centralizer ({g} : Set (GLSymplecticFin 3 (ZMod 2)))) = 4608 := by
  refine ⟨fun h ↦ ⟨?_, (natCard_centralizer_eq_of_isConj h).trans
    natCard_centralizer_sp6F2Class2BRep⟩, fun ⟨hord, hcard⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact (show SemiconjBy c g sp6F2Class2BRep from by
      rw [SemiconjBy, ← hc]; group).orderOf_eq.trans orderOf_sp6F2Class2BRep
  · rcases sp6F2_involution_classification g hord with hA | hB | hC | hD
    · have := (natCard_centralizer_eq_of_isConj hA).trans natCard_centralizer_sp6F2Class2ARep
      omega
    · exact hB
    · have := (natCard_centralizer_eq_of_isConj hC).trans natCard_centralizer_sp6F2Class2CRep
      omega
    · have := (natCard_centralizer_eq_of_isConj hD).trans natCard_centralizer_sp6F2Class2DRep
      omega

/-- Witness: the symplectic transvection $\tau_{e_0,1}$ has exact order $2$. -/
@[simp]
theorem orderOf_sp6F2Class2ARep : orderOf sp6F2Class2ARep = 2 := by
  have hsq : sp6F2Class2ARep ^ 2 = 1 := by
    rw [sq, sp6F2Class2ARep_def, ← GLSymplecticFin.symplecticTransvection_add,
      CharTwo.add_self_eq_zero (1 : ZMod 2), GLSymplecticFin.symplecticTransvection_zero_right]
  have hne : sp6F2Class2ARep ≠ 1 := fun h ↦ by
    have hmul := congrArg (fun x ↦ sp6Mat x *ᵥ Pi.single (3 : Fin 6) (1 : ZMod 2)) h
    rw [sp6F2Class2ARep_def, sp6Mat_mulVec_transvection, sp6Mat_one, Matrix.one_mulVec] at hmul
    have h30 : sp6F2Bilin (Pi.single 3 1) (Pi.single 0 1) = 1 := by
      rw [sp6F2Bilin_apply_explicit]; simp
    have h0 := congrFun hmul 0
    simp [h30] at h0
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
  · exact absurd h1 (fun h ↦ hne (orderOf_eq_one_iff.mp h))
  · exact h2

/-- Sharpness witness: the symplectic transvection $\tau_{e_0,1}$ (class 2A) is an involution
in $\mathrm{Sp}(6, \mathbb{F}_2)$ that is not conjugate to `TauCeti.sp6F2Class2BRep`. -/
theorem not_isConj_symplecticTransvection_sp6F2Class2BRep :
    ¬ IsConj (GLSymplecticFin.symplecticTransvection (Pi.single (0 : Fin 6) (1 : ZMod 2)) 1)
        sp6F2Class2BRep := fun h ↦ by
  have hcard := ((isConj_sp6F2Class2BRep_iff_centralizer_card sp6F2Class2ARep).mp h).2
  rw [natCard_centralizer_sp6F2Class2ARep] at hcard; omega

end InvolutionClassification

end TauCeti
