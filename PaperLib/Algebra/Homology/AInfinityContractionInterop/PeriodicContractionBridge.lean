module

public import PaperLib.Algebra.Homology.CochainContraction.Biprod
public import PaperLib.Algebra.Homology.CochainContraction.Normalization
public import PaperLib.Algebra.Homology.LinearContraction
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct
public import TauCeti.Algebra.Homology.Periodic.Acyclic
public import TauCeti.Algebra.Homology.Periodic.Basic
public import TauCeti.Algebra.Homology.Periodic.Compression.Periodicity
public import TauCeti.Algebra.Homology.Periodic.Unfold
import TauCeti.Algebra.Homology.Periodic.Cone
import TauCeti.Algebra.Homology.Periodic.QuasiIso
import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Strong Deformation Retracts, Tensor Stability, and Periodic Contraction Bridges

Interoperation bridge between strong deformation retracts (special cochain and differential-module
contractions), biproduct and Koszul-twisted tensor product stability, and periodic (`ZMod n`)
homological complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits Category Preadditive
open HomologicalComplex CochainComplex CochainComplex.HomComplex
open TauCeti TauCeti.PeriodicComplex
open scoped TensorProduct ZeroObject

universe v v' u u' w

namespace HomologicalAlgebra.AInfinityContractionInterop

/-! ### 1. Eilenberg–MacLane Side Conditions & Strong Deformation Retracts -/

section SideConditions

variable {C : Type u} [Category.{v} C] [Preadditive C]

section CochainSideConditions

variable {K L : CochainComplex C ℤ}

/-- Strong deformation retract predicate (`h · i = 0`, `p · h = 0`, `h · h = 0`). -/
@[expose]
def IsStrongDeformationRetract (c : TauCeti.Contraction K L) : Prop :=
  (Cochain.ofHom c.incl).comp c.homotopy (zero_add (-1)) = 0 ∧
    c.homotopy.comp (Cochain.ofHom c.proj) (add_zero (-1)) = 0 ∧
    c.homotopy.comp c.homotopy (by lia : (-1 : ℤ) + (-1) = -2) = 0

/-- Defining formula for `IsStrongDeformationRetract`. -/
theorem isStrongDeformationRetract_def (c : TauCeti.Contraction K L) :
    IsStrongDeformationRetract c =
      ((Cochain.ofHom c.incl).comp c.homotopy (zero_add (-1)) = 0 ∧
        c.homotopy.comp (Cochain.ofHom c.proj) (add_zero (-1)) = 0 ∧
        c.homotopy.comp c.homotopy (by lia : (-1 : ℤ) + (-1) = -2) = 0) := rfl

/-- Characterization of `IsStrongDeformationRetract` via the three side conditions. -/
@[simp]
theorem isStrongDeformationRetract_iff (c : TauCeti.Contraction K L) :
    IsStrongDeformationRetract c ↔
      (Cochain.ofHom c.incl).comp c.homotopy (zero_add (-1)) = 0 ∧
        c.homotopy.comp (Cochain.ofHom c.proj) (add_zero (-1)) = 0 ∧
        c.homotopy.comp c.homotopy (by lia : (-1 : ℤ) + (-1) = -2) = 0 := Iff.rfl

/-- Every `TauCeti.SpecialContraction` satisfies `IsStrongDeformationRetract`. -/
theorem isStrongDeformationRetract_specialContraction (s : TauCeti.SpecialContraction K L) :
    IsStrongDeformationRetract s.toContraction :=
  ⟨s.incl_comp_homotopy, s.homotopy_comp_proj, s.homotopy_comp_homotopy⟩

/-- Promote a `TauCeti.Contraction` satisfying `IsStrongDeformationRetract` to
`TauCeti.SpecialContraction`. -/
@[expose] def specialContractionOfIsStrongDeformationRetract (c : TauCeti.Contraction K L)
    (hc : IsStrongDeformationRetract c) : TauCeti.SpecialContraction K L where
  __ := c; incl_comp_homotopy := hc.1; homotopy_comp_proj := hc.2.1
  homotopy_comp_homotopy := hc.2.2

/-- Explicit GLS normalization `c.glsNormalize` satisfies all three side conditions. -/
theorem sideConditions_of_normalizedContraction (c : TauCeti.Contraction K L) :
    (Cochain.ofHom c.glsNormalize.incl).comp c.glsNormalize.homotopy (zero_add (-1)) = 0 ∧
      c.glsNormalize.homotopy.comp (Cochain.ofHom c.glsNormalize.proj) (add_zero (-1)) = 0 ∧
      c.glsNormalize.homotopy.comp c.glsNormalize.homotopy (by lia : (-1 : ℤ) + (-1) = -2) = 0 :=
  ⟨c.glsNormalize.incl_comp_homotopy, c.glsNormalize.homotopy_comp_proj,
    c.glsNormalize.homotopy_comp_homotopy⟩

private theorem specialContraction_homotopy_eq (s : TauCeti.SpecialContraction K L)
    (p q : ℤ) (hqp : q + 1 = p) :
    s.homotopy.v p q (by lia) ≫ K.d q p + K.d p (p + 1) ≫ s.homotopy.v (p + 1) p (by lia) =
      𝟙 (K.X p) - s.proj.f p ≫ s.incl.f p := by
  subst hqp; have hd := Cochain.congr_v s.δ_homotopy (q + 1) (q + 1) (add_zero _)
  rw [δ_v (-1) 0 (by lia) _ (q + 1) (q + 1) (add_zero _) q (q + 1 + 1) (by lia) rfl,
    Cochain.ofHom_v, Int.negOnePow_zero, one_smul] at hd
  simpa only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    HomologicalComplex.comp_f] using hd

private theorem sc_incl_homotopy (s : TauCeti.SpecialContraction K L)
    (p q : ℤ) (hpq : p + (-1) = q) : s.incl.f p ≫ s.homotopy.v p q hpq = 0 := by
  have hv := Cochain.congr_v s.incl_comp_homotopy p q hpq
  rwa [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v] at hv

private theorem sc_homotopy_proj (s : TauCeti.SpecialContraction K L)
    (p q : ℤ) (hpq : p + (-1) = q) : s.homotopy.v p q hpq ≫ s.proj.f q = 0 := by
  have hv := Cochain.congr_v s.homotopy_comp_proj p q hpq
  rwa [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v] at hv

private theorem sc_homotopy_sq (s : TauCeti.SpecialContraction K L)
    (p q r : ℤ) (hpq : p + (-1) = q) (hqr : q + (-1) = r) :
    s.homotopy.v p q hpq ≫ s.homotopy.v q r hqr = 0 := by
  have hv := Cochain.congr_v s.homotopy_comp_homotopy p r (by lia)
  rwa [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) p q r hpq hqr, Cochain.zero_v] at hv

/-- Degreewise component form of the side conditions and contracting equation for
`c.glsNormalize`. -/
theorem sideConditions_component_of_normalizedContraction
    (c : TauCeti.Contraction K L) (p : ℤ) :
    c.glsNormalize.incl.f p ≫ c.glsNormalize.homotopy.v p (p - 1) (by lia) = 0 ∧
      c.glsNormalize.homotopy.v p (p - 1) (by lia) ≫ c.glsNormalize.proj.f (p - 1) = 0 ∧
      c.glsNormalize.homotopy.v p (p - 1) (by lia) ≫
        c.glsNormalize.homotopy.v (p - 1) (p - 2) (by lia) = 0 ∧
      c.glsNormalize.homotopy.v p (p - 1) (by lia) ≫ K.d (p - 1) p +
        K.d p (p + 1) ≫ c.glsNormalize.homotopy.v (p + 1) p (by lia) =
        𝟙 (K.X p) - c.glsNormalize.proj.f p ≫ c.glsNormalize.incl.f p :=
  ⟨sc_incl_homotopy c.glsNormalize p (p - 1) (by lia),
    sc_homotopy_proj c.glsNormalize p (p - 1) (by lia),
    sc_homotopy_sq c.glsNormalize p (p - 1) (p - 2) (by lia) (by lia),
    specialContraction_homotopy_eq c.glsNormalize p (p - 1) (sub_add_cancel p 1)⟩

/-- Explicit GLS normalization `c.glsNormalize` yields a strong deformation retract. -/
theorem isStrongDeformationRetract_glsNormalize (c : TauCeti.Contraction K L) :
    IsStrongDeformationRetract c.glsNormalize.toContraction :=
  isStrongDeformationRetract_specialContraction c.glsNormalize

end CochainSideConditions

/-- Linear differential-module normalization satisfies `h' ∘ₗ i = 0`, `p ∘ₗ h' = 0`,
`h' ∘ₗ h' = 0`, and `h' ∘ₗ dM ∘ₗ h' = h'`. -/
theorem linearSideConditions_of_normalizedContraction {R : Type u} {M : Type v} {N : Type w}
    [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {dM : Module.End R M} {dN : Module.End R N} (c : TauCeti.LinearContraction dM dN)
    (hdM : dM ∘ₗ dM = 0) :
    (c.normalize hdM).homotopy ∘ₗ (c.normalize hdM).incl = 0 ∧
      (c.normalize hdM).proj ∘ₗ (c.normalize hdM).homotopy = 0 ∧
      (c.normalize hdM).homotopy ∘ₗ (c.normalize hdM).homotopy = 0 ∧
      (c.normalize hdM).homotopy ∘ₗ dM ∘ₗ (c.normalize hdM).homotopy =
        (c.normalize hdM).homotopy :=
  ⟨(c.normalize hdM).homotopy_comp_incl, (c.normalize hdM).proj_comp_homotopy,
    (c.normalize hdM).homotopy_comp_homotopy, (c.normalize hdM).homotopy_comp_dM_comp_homotopy⟩

end SideConditions

/-! ### 2. Direct-Sum (Biproduct) & Tensor Stability of Strong Deformation Retracts -/

section Stability

section CochainBiprod

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

private theorem cochain_biprod_comp {K K' L L' A B E F D : CochainComplex C ℤ} {m n mn : ℤ}
    {hmn : m + n = mn} (z₁ : Cochain A B m) (z₂ : Cochain E D n) (π : K ⊞ K' ⟶ A)
    (ι : D ⟶ L ⊞ L') (j : B ⟶ F) (p : F ⟶ E) :
    ((Cochain.ofHom π).comp (z₁.comp (Cochain.ofHom j) (add_zero m)) (zero_add m)).comp
      ((Cochain.ofHom p).comp (z₂.comp (Cochain.ofHom ι) (add_zero n)) (zero_add n)) hmn =
      (Cochain.ofHom π).comp ((z₁.comp ((Cochain.ofHom (j ≫ p)).comp z₂ (zero_add n)) hmn).comp
        (Cochain.ofHom ι) (add_zero mn)) (zero_add mn) := by
  rw [Cochain.comp_assoc_of_first_is_zero_cochain, Cochain.comp_assoc_of_second_is_zero_cochain,
    ← Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom j) _ _ (zero_add n),
    ← Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain (Cochain.ofHom (j ≫ p))
      z₂ (Cochain.ofHom ι) (zero_add n), ← Cochain.comp_assoc_of_third_is_zero_cochain z₁
      ((Cochain.ofHom (j ≫ p)).comp z₂ (zero_add n)) (Cochain.ofHom ι) hmn]

private theorem cochain_map_comp_proj {A B A' B' E E' D L₀ : CochainComplex C ℤ} {n : ℤ}
    (φ : A ⟶ B) (ψ : A' ⟶ B') (pB : B ⊞ B' ⟶ E') (pA : A ⊞ A' ⟶ E) (α : E ⟶ E')
    (hp : Limits.biprod.map φ ψ ≫ pB = pA ≫ α) (z : Cochain E' D n) (ι : D ⟶ L₀) :
    (Cochain.ofHom (Limits.biprod.map φ ψ)).comp ((Cochain.ofHom pB).comp
      (z.comp (Cochain.ofHom ι) (add_zero n)) (zero_add n)) (zero_add n) = (Cochain.ofHom pA).comp
        (((Cochain.ofHom α).comp z (zero_add n)).comp (Cochain.ofHom ι) (add_zero n))
        (zero_add n) := by
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, hp, Cochain.ofHom_comp,
    Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom pA),
    ← Cochain.comp_assoc_of_third_is_zero_cochain (Cochain.ofHom α) z (Cochain.ofHom ι)
      (zero_add n)]

private theorem cochain_inj_comp_map {K₀ A E E' D D' B B' : CochainComplex C ℤ} {n : ℤ}
    (φ : D ⟶ B) (ψ : D' ⟶ B') (jD : E ⟶ D ⊞ D') (jB : E' ⟶ B ⊞ B') (α : E ⟶ E')
    (hj : jD ≫ Limits.biprod.map φ ψ = α ≫ jB) (π : K₀ ⟶ A) (z : Cochain A E n) :
    ((Cochain.ofHom π).comp (z.comp (Cochain.ofHom jD) (add_zero n)) (zero_add n)).comp
      (Cochain.ofHom (Limits.biprod.map φ ψ)) (add_zero n) = (Cochain.ofHom π).comp
        ((z.comp (Cochain.ofHom α) (add_zero n)).comp (Cochain.ofHom jB) (add_zero n))
        (zero_add n) := by
  rw [Cochain.comp_assoc_of_first_is_zero_cochain, Cochain.comp_assoc_of_second_is_zero_cochain,
    ← Cochain.ofHom_comp, hj, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain]

private theorem cochain_diff_biprod (X X' : CochainComplex C ℤ) : Cochain.diff (X ⊞ X') =
    (Cochain.ofHom (Limits.biprod.fst : X ⊞ X' ⟶ X)).comp
      ((Cochain.diff X).comp (Cochain.ofHom Limits.biprod.inl) (add_zero 1)) (zero_add 1) +
    (Cochain.ofHom (Limits.biprod.snd : X ⊞ X' ⟶ X')).comp
      ((Cochain.diff X').comp (Cochain.ofHom Limits.biprod.inr) (add_zero 1)) (zero_add 1) := by
  apply Cochain.ext; intro p q _; simp only [Cochain.add_v, Cochain.zero_cochain_comp_v,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.diff_v]
  apply HomologicalComplex.biprodX_ext_from (K := X) (L := X')
  · rw [← (Limits.biprod.inl : X ⟶ X ⊞ X').comm p q, comp_add,
      HomologicalComplex.biprod_inl_fst_f_assoc, HomologicalComplex.biprod_inl_snd_f_assoc,
      zero_comp, add_zero]
  · rw [← (Limits.biprod.inr : X' ⟶ X ⊞ X').comm p q, comp_add,
      HomologicalComplex.biprod_inr_fst_f_assoc, HomologicalComplex.biprod_inr_snd_f_assoc,
      zero_comp, zero_add]

private theorem reducedHomotopy_biprod {K L K' L' : CochainComplex C ℤ}
    (c : TauCeti.Contraction K L) (c' : TauCeti.Contraction K' L') :
    (c.biprod c').reducedHomotopy = (Cochain.ofHom (Limits.biprod.fst : K ⊞ K' ⟶ K)).comp
        (c.reducedHomotopy.comp (Cochain.ofHom Limits.biprod.inl) (add_zero (-1)))
        (zero_add (-1)) + (Cochain.ofHom (Limits.biprod.snd : K ⊞ K' ⟶ K')).comp
        (c'.reducedHomotopy.comp (Cochain.ofHom Limits.biprod.inr) (add_zero (-1)))
        (zero_add (-1)) := by
  rw [TauCeti.Contraction.reducedHomotopy_def, TauCeti.Contraction.idemCompl_biprod,
    TauCeti.Contraction.biprod_homotopy, Cochain.add_comp, Cochain.comp_add,
    cochain_inj_comp_map _ _ _ _ _ (Limits.biprod.inl_map c.idemCompl c'.idemCompl),
    cochain_inj_comp_map _ _ _ _ _ (Limits.biprod.inr_map c.idemCompl c'.idemCompl),
    cochain_map_comp_proj _ _ _ _ _ (Limits.biprod.map_fst c.idemCompl c'.idemCompl),
    cochain_map_comp_proj _ _ _ _ _ (Limits.biprod.map_snd c.idemCompl c'.idemCompl),
    ← TauCeti.Contraction.reducedHomotopy_def, ← TauCeti.Contraction.reducedHomotopy_def]

/-- Explicit GLS normalization commutes with binary biproducts of cochain contractions. -/
@[simp, grind =] theorem glsNormalize_biprod {K L K' L' : CochainComplex C ℤ}
    (c : TauCeti.Contraction K L) (c' : TauCeti.Contraction K' L') :
    (c.biprod c').glsNormalize = c.glsNormalize.biprod c'.glsNormalize := by
  apply TauCeti.SpecialContraction.ext <;> [simp; simp; skip]
  simp only [TauCeti.Contraction.glsNormalize_homotopy, TauCeti.SpecialContraction.biprod_homotopy,
    TauCeti.Contraction.normalizedHomotopy_def, ← TauCeti.Contraction.reducedHomotopy_def]
  rw [reducedHomotopy_biprod, cochain_diff_biprod]
  simp only [Cochain.add_comp, Cochain.comp_add, cochain_biprod_comp, Limits.biprod.inl_fst,
    Limits.biprod.inr_snd, Limits.biprod.inl_snd, Limits.biprod.inr_fst, Cochain.id_comp,
    Cochain.ofHom_zero, Cochain.zero_comp, Cochain.comp_zero, add_zero, zero_add]

/-- Interchange law between binary biproducts and vertical composition of special contractions. -/
theorem specialContraction_biprod_trans {K L M K' L' M' : CochainComplex C ℤ}
    (s₁ : TauCeti.SpecialContraction K L) (s₂ : TauCeti.SpecialContraction L M)
    (s₁' : TauCeti.SpecialContraction K' L') (s₂' : TauCeti.SpecialContraction L' M') :
    (s₁.trans s₂).biprod (s₁'.trans s₂') = (s₁.biprod s₁').trans (s₂.biprod s₂') := by
  apply TauCeti.SpecialContraction.ext <;>
    [simp only [TauCeti.SpecialContraction.biprod_incl, TauCeti.SpecialContraction.trans_incl];
     simp only [TauCeti.SpecialContraction.biprod_proj, TauCeti.SpecialContraction.trans_proj];
     skip]
  · apply Limits.biprod.hom_ext' <;> simp
  · apply Limits.biprod.hom_ext' <;> simp
  · simp only [TauCeti.SpecialContraction.biprod_homotopy,
      TauCeti.SpecialContraction.trans_homotopy, TauCeti.SpecialContraction.biprod_proj,
      TauCeti.SpecialContraction.biprod_incl, Cochain.comp_add, Cochain.add_comp]
    rw [cochain_inj_comp_map _ _ _ _ s₁.incl
        (Limits.biprod.inl_map s₁.incl s₁'.incl) _ s₂.homotopy,
      cochain_inj_comp_map _ _ _ _ s₁'.incl
        (Limits.biprod.inr_map s₁.incl s₁'.incl) _ s₂'.homotopy,
      cochain_map_comp_proj _ _ _ _ s₁.proj
        (Limits.biprod.map_fst s₁.proj s₁'.proj) _ (Limits.biprod.inl : K ⟶ K ⊞ K'),
      cochain_map_comp_proj _ _ _ _ s₁'.proj
        (Limits.biprod.map_snd s₁.proj s₁'.proj) _ (Limits.biprod.inr : K' ⟶ K ⊞ K')]; abel

/-- Binary biproducts preserve the `IsStrongDeformationRetract` predicate. -/
theorem isStrongDeformationRetract_biprod {K L K' L' : CochainComplex C ℤ}
    {c : TauCeti.Contraction K L} {c' : TauCeti.Contraction K' L'}
    (hc : IsStrongDeformationRetract c) (hc' : IsStrongDeformationRetract c') :
    IsStrongDeformationRetract (c.biprod c') := by
  have h := isStrongDeformationRetract_specialContraction
    ((specialContractionOfIsStrongDeformationRetract c hc).biprod
      (specialContractionOfIsStrongDeformationRetract c' hc'))
  rwa [TauCeti.SpecialContraction.toContraction_biprod] at h

end CochainBiprod

section LinearProdStability

variable {R : Type*} [Ring R] {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Interchange law between direct products and vertical composition of linear special
contractions. -/
theorem linearSpecialContraction_prod_trans {M' N' P' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P']
    {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    {dM' : Module.End R M'} {dN' : Module.End R N'} {dP' : Module.End R P'}
    (c₁ : TauCeti.LinearSpecialContraction dM dN) (c₂ : TauCeti.LinearSpecialContraction dN dP)
    (c₁' : TauCeti.LinearSpecialContraction dM' dN')
    (c₂' : TauCeti.LinearSpecialContraction dN' dP') :
    (c₁.trans c₂).prod (c₁'.trans c₂') = (c₁.prod c₁').trans (c₂.prod c₂') := by
  apply TauCeti.LinearSpecialContraction.ext <;> ext x <;> simp

end LinearProdStability

section LinearStability

variable {R : Type*} [CommRing R] {M N C : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup C] [Module R C]

/-- Left tensoring a graded `LinearSpecialContraction` `(i, p, h)` with `(C, b)` of degree `1`. -/
@[expose] noncomputable def linearSpecialContractionLTensor
    (GC : TauCeti.InternalGrading R C ℤ) (b : Module.End R C)
    (hb : TauCeti.LinearMap.IsHomogeneous b GC.piece GC.piece 1)
    {dM : Module.End R M} {dN : Module.End R N} (c : TauCeti.LinearSpecialContraction dM dN) :
    TauCeti.LinearSpecialContraction
      (b.rTensor M + dM.lTensor C ∘ₗ (GC.koszulTwist 1).rTensor M)
      (b.rTensor N + dN.lTensor C ∘ₗ (GC.koszulTwist 1).rTensor N) where
  incl := c.incl.lTensor C; proj := c.proj.lTensor C
  homotopy := TensorProduct.map (GC.koszulTwist 1) c.homotopy
  dM_comp_incl := by apply TensorProduct.ext'; intro _ _; simp
  proj_comp_dM := by apply TensorProduct.ext'; intro _ _; simp
  proj_comp_incl := by apply TensorProduct.ext'; intro _ _; simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    apply TensorProduct.ext'; intro x y
    have hτb : GC.koszulTwist 1 (b x) = -b (GC.koszulTwist 1 x) := by
      simpa using hb.koszulTwist_apply 1 x
    have hc := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, map_add,
      InternalGrading.koszulTwist_koszulTwist, LinearMap.sub_apply, LinearMap.id_apply] at hc ⊢
    rw [hτb, TensorProduct.neg_tmul, ← TensorProduct.tmul_sub, ← hc, TensorProduct.tmul_add]; abel
  homotopy_comp_incl := by apply TensorProduct.ext'; intro _ _; simp
  proj_comp_homotopy := by apply TensorProduct.ext'; intro _ _; simp
  homotopy_comp_homotopy := by apply TensorProduct.ext'; intro _ _; simp

private theorem isHomogeneous_koszulTwist (G : TauCeti.InternalGrading R C ℤ) (q : ℤ) :
    TauCeti.LinearMap.IsHomogeneous (G.koszulTwist q) G.piece G.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx; simpa using G.koszulTwist_mem_piece hx q

private theorem isHomogeneous_lTensor_map {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {G : TauCeti.InternalGrading R M₁ ℤ}
    {G' : TauCeti.InternalGrading R M₂ ℤ} {f : M₁ →ₗ[R] M₂} {a : ℤ}
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece G'.piece a)
    (K : TauCeti.InternalGrading R C ℤ) : TauCeti.LinearMap.IsHomogeneous (f.lTensor C)
      (K.tensorProduct G).piece (K.tensorProduct G').piece a := by
  simpa only [LinearMap.lTensor_def, zero_add] using
    (TauCeti.LinearMap.isHomogeneous_id (R := R) K.piece).tensorProduct hf

section LTensorAPI

variable (GC : TauCeti.InternalGrading R C ℤ) (b : Module.End R C)
  (hb : TauCeti.LinearMap.IsHomogeneous b GC.piece GC.piece 1)
  {dM : Module.End R M} {dN : Module.End R N} (c : TauCeti.LinearSpecialContraction dM dN)

/-- Inclusion of `linearSpecialContractionLTensor` is `1 ⊗ c.incl`. -/
@[simp, grind =] theorem linearSpecialContractionLTensor_incl :
    (linearSpecialContractionLTensor GC b hb c).incl = c.incl.lTensor C := rfl

/-- Projection of `linearSpecialContractionLTensor` is `1 ⊗ c.proj`. -/
@[simp, grind =] theorem linearSpecialContractionLTensor_proj :
    (linearSpecialContractionLTensor GC b hb c).proj = c.proj.lTensor C := rfl

/-- Homotopy of `linearSpecialContractionLTensor` is `τ_C ⊗ c.homotopy`. -/
@[simp, grind =] theorem linearSpecialContractionLTensor_homotopy :
    (linearSpecialContractionLTensor GC b hb c).homotopy =
      TensorProduct.map (GC.koszulTwist 1) c.homotopy := rfl

/-- Inclusion of `linearSpecialContractionLTensor` has degree `0`. -/
theorem isHomogeneous_linearSpecialContractionLTensor_incl (GM : TauCeti.InternalGrading R M ℤ)
    (GN : TauCeti.InternalGrading R N ℤ)
    (hincl : TauCeti.LinearMap.IsHomogeneous c.incl GN.piece GM.piece 0) :
    TauCeti.LinearMap.IsHomogeneous (linearSpecialContractionLTensor GC b hb c).incl
      (GC.tensorProduct GN).piece (GC.tensorProduct GM).piece 0 := by
  rw [linearSpecialContractionLTensor_incl]; exact isHomogeneous_lTensor_map hincl GC

/-- Projection of `linearSpecialContractionLTensor` has degree `0`. -/
theorem isHomogeneous_linearSpecialContractionLTensor_proj (GM : TauCeti.InternalGrading R M ℤ)
    (GN : TauCeti.InternalGrading R N ℤ)
    (hproj : TauCeti.LinearMap.IsHomogeneous c.proj GM.piece GN.piece 0) :
    TauCeti.LinearMap.IsHomogeneous (linearSpecialContractionLTensor GC b hb c).proj
      (GC.tensorProduct GM).piece (GC.tensorProduct GN).piece 0 := by
  rw [linearSpecialContractionLTensor_proj]; exact isHomogeneous_lTensor_map hproj GC

/-- Homotopy of `linearSpecialContractionLTensor` has degree `-1`. -/
theorem isHomogeneous_linearSpecialContractionLTensor_homotopy (GM : TauCeti.InternalGrading R M ℤ)
    (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy GM.piece GM.piece (-1)) :
    TauCeti.LinearMap.IsHomogeneous (linearSpecialContractionLTensor GC b hb c).homotopy
      (GC.tensorProduct GM).piece (GC.tensorProduct GM).piece (-1) := by
  simpa only [linearSpecialContractionLTensor_homotopy, zero_add] using
    (isHomogeneous_koszulTwist GC 1).tensorProduct hh

end LTensorAPI

section TensorTwo

variable {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {dM₁ : Module.End R M₁} {dN₁ : Module.End R N₁} {dM₂ : Module.End R M₂} {dN₂ : Module.End R N₂}

/-- Tensor product of two graded `LinearSpecialContraction`s on `M₁ ⊗ M₂` onto `N₁ ⊗ N₂`. -/
@[expose]
noncomputable def linearSpecialContractionTensor (GM₁ : TauCeti.InternalGrading R M₁ ℤ)
    (GN₁ : TauCeti.InternalGrading R N₁ ℤ) (c₁ : TauCeti.LinearSpecialContraction dM₁ dN₁)
    (c₂ : TauCeti.LinearSpecialContraction dM₂ dN₂)
    (hh₁ : TauCeti.LinearMap.IsHomogeneous c₁.homotopy GM₁.piece GM₁.piece (-1))
    (hincl₁ : TauCeti.LinearMap.IsHomogeneous c₁.incl GN₁.piece GM₁.piece 0)
    (hproj₁ : TauCeti.LinearMap.IsHomogeneous c₁.proj GM₁.piece GN₁.piece 0)
    (hdN₁ : TauCeti.LinearMap.IsHomogeneous dN₁ GN₁.piece GN₁.piece 1) :
    TauCeti.LinearSpecialContraction
      (dM₁.rTensor M₂ + dM₂.lTensor M₁ ∘ₗ (GM₁.koszulTwist 1).rTensor M₂)
      (dN₁.rTensor N₂ + dN₂.lTensor N₁ ∘ₗ (GN₁.koszulTwist 1).rTensor N₂) :=
  (c₁.rTensor hh₁ hincl₁ hproj₁ dM₂).trans (linearSpecialContractionLTensor GN₁ dN₁ hdN₁ c₂)

section TensorTwoAPI

variable (GM₁ : TauCeti.InternalGrading R M₁ ℤ) (GN₁ : TauCeti.InternalGrading R N₁ ℤ)
  (c₁ : TauCeti.LinearSpecialContraction dM₁ dN₁)
  (c₂ : TauCeti.LinearSpecialContraction dM₂ dN₂)
  (hh₁ : TauCeti.LinearMap.IsHomogeneous c₁.homotopy GM₁.piece GM₁.piece (-1))
  (hincl₁ : TauCeti.LinearMap.IsHomogeneous c₁.incl GN₁.piece GM₁.piece 0)
  (hproj₁ : TauCeti.LinearMap.IsHomogeneous c₁.proj GM₁.piece GN₁.piece 0)
  (hdN₁ : TauCeti.LinearMap.IsHomogeneous dN₁ GN₁.piece GN₁.piece 1)

/-- Inclusion of `linearSpecialContractionTensor` is `c₁.incl ⊗ c₂.incl`. -/
@[simp, grind =] theorem linearSpecialContractionTensor_incl :
    (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).incl =
      TensorProduct.map c₁.incl c₂.incl := by
  rw [linearSpecialContractionTensor, TauCeti.LinearSpecialContraction.trans_incl,
    TauCeti.LinearSpecialContraction.rTensor_incl, linearSpecialContractionLTensor_incl]
  apply TensorProduct.ext'; intro _ _; simp

/-- Projection of `linearSpecialContractionTensor` is `c₁.proj ⊗ c₂.proj`. -/
@[simp, grind =] theorem linearSpecialContractionTensor_proj :
    (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).proj =
      TensorProduct.map c₁.proj c₂.proj := by
  rw [linearSpecialContractionTensor, TauCeti.LinearSpecialContraction.trans_proj,
    TauCeti.LinearSpecialContraction.rTensor_proj, linearSpecialContractionLTensor_proj]
  apply TensorProduct.ext'; intro _ _; simp

/-- Homotopy of `linearSpecialContractionTensor`. -/
@[simp, grind =] theorem linearSpecialContractionTensor_homotopy :
    (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).homotopy =
      c₁.homotopy.rTensor M₂ +
        TensorProduct.map (c₁.incl ∘ₗ c₁.proj ∘ₗ GM₁.koszulTwist 1) c₂.homotopy := by
  rw [linearSpecialContractionTensor, TauCeti.LinearSpecialContraction.trans_homotopy,
    TauCeti.LinearSpecialContraction.rTensor_homotopy,
    TauCeti.LinearSpecialContraction.rTensor_incl,
    TauCeti.LinearSpecialContraction.rTensor_proj, linearSpecialContractionLTensor_homotopy]
  apply TensorProduct.ext'; intro x y
  simp [show GN₁.koszulTwist 1 (c₁.proj x) = c₁.proj (GM₁.koszulTwist 1 x) from
    by simpa using hproj₁.koszulTwist_apply 1 x]

/-- Inclusion of `linearSpecialContractionTensor` has degree `0`. -/
theorem isHomogeneous_linearSpecialContractionTensor_incl
    (GM₂ : TauCeti.InternalGrading R M₂ ℤ) (GN₂ : TauCeti.InternalGrading R N₂ ℤ)
    (hincl₂ : TauCeti.LinearMap.IsHomogeneous c₂.incl GN₂.piece GM₂.piece 0) :
    TauCeti.LinearMap.IsHomogeneous
      (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).incl
      (GN₁.tensorProduct GN₂).piece (GM₁.tensorProduct GM₂).piece 0 := by
  rw [linearSpecialContractionTensor_incl]
  simpa only [add_zero] using hincl₁.tensorProduct hincl₂

/-- Projection of `linearSpecialContractionTensor` has degree `0`. -/
theorem isHomogeneous_linearSpecialContractionTensor_proj
    (GM₂ : TauCeti.InternalGrading R M₂ ℤ) (GN₂ : TauCeti.InternalGrading R N₂ ℤ)
    (hproj₂ : TauCeti.LinearMap.IsHomogeneous c₂.proj GM₂.piece GN₂.piece 0) :
    TauCeti.LinearMap.IsHomogeneous
      (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).proj
      (GM₁.tensorProduct GM₂).piece (GN₁.tensorProduct GN₂).piece 0 := by
  rw [linearSpecialContractionTensor_proj]
  simpa only [add_zero] using hproj₁.tensorProduct hproj₂

/-- Homotopy of `linearSpecialContractionTensor` has degree `-1`. -/
theorem isHomogeneous_linearSpecialContractionTensor_homotopy
    (GM₂ : TauCeti.InternalGrading R M₂ ℤ)
    (hh₂ : TauCeti.LinearMap.IsHomogeneous c₂.homotopy GM₂.piece GM₂.piece (-1)) :
    TauCeti.LinearMap.IsHomogeneous
      (linearSpecialContractionTensor GM₁ GN₁ c₁ c₂ hh₁ hincl₁ hproj₁ hdN₁).homotopy
      (GM₁.tensorProduct GM₂).piece (GM₁.tensorProduct GM₂).piece (-1) := by
  rw [linearSpecialContractionTensor_homotopy]; refine (hh₁.rTensor GM₂).add ?_
  have h1 : TauCeti.LinearMap.IsHomogeneous (c₁.proj ∘ₗ GM₁.koszulTwist 1) GM₁.piece GN₁.piece 0 :=
    by simpa only [zero_add] using hproj₁.comp (isHomogeneous_koszulTwist GM₁ 1)
  have h0 : TauCeti.LinearMap.IsHomogeneous
      (c₁.incl ∘ₗ c₁.proj ∘ₗ GM₁.koszulTwist 1) GM₁.piece GM₁.piece 0 := by
    simpa only [zero_add] using hincl₁.comp h1
  simpa only [zero_add] using h0.tensorProduct hh₂

end TensorTwoAPI

end TensorTwo

end LinearStability

end Stability

/-! ### 3. Periodic Contractions, Acyclicity, Mapping Cones, & Periodicity Isomorphisms -/

section PeriodicBridge

private theorem comp_f_eq_id {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*}
    {c : ComplexShape ι} {X Y : HomologicalComplex C c} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : f ≫ g = 𝟙 X) (i : ι) : f.f i ≫ g.f i = 𝟙 (X.X i) := HomologicalComplex.congr_hom h i

private theorem comp_f_eq_zero {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*}
    {c : ComplexShape ι} {X Y Z : HomologicalComplex C c} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : f ≫ g = 0) (i : ι) : f.f i ≫ g.f i = 0 := HomologicalComplex.congr_hom h i

section PeriodicContractionDefs

variable {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ}

/-- A **periodic contraction** of an `n`-periodic cochain complex `K` onto `L`. -/
@[ext] structure PeriodicContraction (K L : CochainComplex C (ZMod n)) where
  /-- Inclusion of the retract complex. -/ incl : L ⟶ K
  /-- Projection onto the retract complex. -/ proj : K ⟶ L
  /-- Contracting chain homotopy between `𝟙 K` and `proj ≫ incl`. -/
  homotopy : Homotopy (𝟙 K) (proj ≫ incl)
  /-- Projection retracts inclusion. -/ incl_comp_proj : incl ≫ proj = 𝟙 L

attribute [simp, reassoc] PeriodicContraction.incl_comp_proj

/-- A **periodic special contraction** satisfies the three Eilenberg–MacLane side conditions. -/
@[ext] structure PeriodicSpecialContraction (K L : CochainComplex C (ZMod n)) extends
    PeriodicContraction K L where
  /-- Homotopy annihilates inclusion. -/
  incl_comp_homotopy : ∀ i : ZMod n, incl.f i ≫ homotopy.hom i (i - 1) = 0
  /-- Projection annihilates homotopy. -/
  homotopy_comp_proj : ∀ i : ZMod n, homotopy.hom i (i - 1) ≫ proj.f (i - 1) = 0
  /-- Homotopy squares to zero. -/
  homotopy_comp_homotopy :
    ∀ i : ZMod n, homotopy.hom i (i - 1) ≫ homotopy.hom (i - 1) (i - 2) = 0

attribute [simp, reassoc] PeriodicSpecialContraction.incl_comp_homotopy
  PeriodicSpecialContraction.homotopy_comp_proj
attribute [simp, reassoc] PeriodicSpecialContraction.homotopy_comp_homotopy

/-- Two periodic special contractions agree when their underlying periodic contractions agree. -/
theorem PeriodicSpecialContraction.ext_toPeriodicContraction
    {K L : CochainComplex C (ZMod n)} {s₁ s₂ : PeriodicSpecialContraction K L}
    (h : s₁.toPeriodicContraction = s₂.toPeriodicContraction) : s₁ = s₂ := by
  rcases s₁ with ⟨c₁, _, _, _⟩; rcases s₂ with ⟨c₂, _, _, _⟩; dsimp only at h; subst h; rfl

namespace PeriodicContraction

variable {K L : CochainComplex C (ZMod n)}

/-- The complementary idempotent `𝟙 K - c.proj ≫ c.incl` of a periodic contraction. -/
@[expose] def idemCompl (c : PeriodicContraction K L) : K ⟶ K := 𝟙 K - c.proj ≫ c.incl

/-- Defining equation for `PeriodicContraction.idemCompl`. -/
theorem idemCompl_def (c : PeriodicContraction K L) : c.idemCompl = 𝟙 K - c.proj ≫ c.incl := rfl

@[simp, reassoc] theorem incl_comp_idemCompl (c : PeriodicContraction K L) :
    c.incl ≫ c.idemCompl = 0 := by
  rw [idemCompl_def, comp_sub, comp_id, ← assoc, c.incl_comp_proj, id_comp, sub_self]

@[simp, reassoc] theorem idemCompl_comp_proj (c : PeriodicContraction K L) :
    c.idemCompl ≫ c.proj = 0 := by
  rw [idemCompl_def, sub_comp, id_comp, assoc, c.incl_comp_proj, comp_id, sub_self]

@[simp, reassoc] theorem idemCompl_comp_idemCompl (c : PeriodicContraction K L) :
    c.idemCompl ≫ c.idemCompl = c.idemCompl := by
  rw [idemCompl_def, sub_comp, id_comp, comp_sub, comp_id, assoc, ← assoc c.incl,
    c.incl_comp_proj, id_comp, sub_self, sub_zero]

private theorem idemCompl_sq_at (c : PeriodicContraction K L) (j : ZMod n) :
    c.idemCompl.f j ≫ c.idemCompl.f j = c.idemCompl.f j :=
  HomologicalComplex.congr_hom c.idemCompl_comp_idemCompl j

private theorem comm_at (c : PeriodicContraction K L) (i : ZMod n) :
    K.d i (i + 1) ≫ c.homotopy.hom (i + 1) i + c.homotopy.hom i (i - 1) ≫ K.d (i - 1) i =
      c.idemCompl.f i := by
  have hc := c.homotopy.comm i
  rw [dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl),
    prevD_eq _ (ComplexShape.up_mk (i - 1) i (sub_add_cancel i 1))] at hc
  rw [idemCompl_def, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    HomologicalComplex.comp_f, ← sub_eq_iff_eq_add.mpr hc]; abel

private def step1Hom (c : PeriodicContraction K L) (i j : ZMod n) : K.X i ⟶ K.X j :=
  if j + 1 = i then c.idemCompl.f i ≫ c.homotopy.hom i j ≫ c.idemCompl.f j else 0

private theorem step1Hom_eq (c : PeriodicContraction K L) {i j : ZMod n} (h : j + 1 = i) :
    step1Hom c i j = c.idemCompl.f i ≫ c.homotopy.hom i j ≫ c.idemCompl.f j :=
  ite_eq_left_iff.mpr fun hne ↦ absurd h hne

private theorem step1Hom_comm_at (c : PeriodicContraction K L) (i : ZMod n) :
    K.d i (i + 1) ≫ step1Hom c (i + 1) i + step1Hom c i (i - 1) ≫ K.d (i - 1) i =
      c.idemCompl.f i := by
  have hL : c.idemCompl.f i ≫ (K.d i (i + 1) ≫ c.homotopy.hom (i + 1) i +
      c.homotopy.hom i (i - 1) ≫ K.d (i - 1) i) ≫ c.idemCompl.f i =
      K.d i (i + 1) ≫ step1Hom c (i + 1) i + step1Hom c i (i - 1) ≫ K.d (i - 1) i := by
    rw [step1Hom_eq c rfl, step1Hom_eq c (sub_add_cancel i 1), add_comp, comp_add, assoc, assoc,
      assoc, ← assoc (c.idemCompl.f i) (K.d i (i + 1)), c.idemCompl.comm i (i + 1), assoc, assoc]
    congr 1; rw [← c.idemCompl.comm (i - 1) i]
  rw [c.comm_at i, c.idemCompl_sq_at i, c.idemCompl_sq_at i] at hL; exact hL.symm

private def step2Hom (c : PeriodicContraction K L) (i j : ZMod n) : K.X i ⟶ K.X j :=
  if j + 1 = i then step1Hom c i j ≫ K.d j i ≫ step1Hom c i j else 0

private theorem step2Hom_eq (c : PeriodicContraction K L) {i j : ZMod n} (h : j + 1 = i) :
    step2Hom c i j = step1Hom c i j ≫ K.d j i ≫ step1Hom c i j :=
  ite_eq_left_iff.mpr fun hne ↦ absurd h hne

private theorem step1Hom_sq_comm (c : PeriodicContraction K L) (i : ZMod n) :
    K.d i (i + 1) ≫ (step1Hom c (i + 1) i ≫ step1Hom c i (i - 1)) =
      (step1Hom c i (i - 1) ≫ step1Hom c (i - 1) (i - 2)) ≫ K.d (i - 2) (i - 1) := by
  have hidL (a : ZMod n) : c.idemCompl.f a ≫ step1Hom c a (a - 1) = step1Hom c a (a - 1) := by
    rw [step1Hom_eq c (sub_add_cancel a 1), ← assoc, c.idemCompl_sq_at a]
  have hidR : step1Hom c i (i - 1) ≫ c.idemCompl.f (i - 1) = step1Hom c i (i - 1) := by
    rw [step1Hom_eq c (sub_add_cancel i 1), assoc, assoc, c.idemCompl_sq_at (i - 1)]
  have h1r := congrArg (· ≫ step1Hom c i (i - 1)) (c.step1Hom_comm_at i)
  have h2l := congrArg (step1Hom c i (i - 1) ≫ ·) (c.step1Hom_comm_at (i - 1))
  simp only [add_comp, comp_add, assoc, hidL, hidR] at h1r h2l
  rw [sub_add_cancel i 1, show (i : ZMod n) - 1 - 1 = i - 2 from by ring] at h2l
  rw [eq_sub_of_add_eq h1r, assoc, eq_sub_of_add_eq' h2l]

private theorem step2Hom_eq_sub (c : PeriodicContraction K L) (i : ZMod n) :
    step2Hom c i (i - 1) =
      step1Hom c i (i - 1) - K.d i (i + 1) ≫ step1Hom c (i + 1) i ≫ step1Hom c i (i - 1) := by
  have hidL : c.idemCompl.f i ≫ step1Hom c i (i - 1) = step1Hom c i (i - 1) := by
    rw [step1Hom_eq c (sub_add_cancel i 1), ← assoc, c.idemCompl_sq_at i]
  have h1r := congrArg (· ≫ step1Hom c i (i - 1)) (c.step1Hom_comm_at i)
  simp only [add_comp, assoc, hidL] at h1r
  rw [step2Hom_eq c (sub_add_cancel i 1)]; exact eq_sub_of_add_eq' h1r

private theorem step2Hom_comm (c : PeriodicContraction K L) (i : ZMod n) :
    (𝟙 K : K ⟶ K).f i = dNext i (step2Hom c) + prevD i (step2Hom c) + (c.proj ≫ c.incl).f i := by
  rw [dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl),
    prevD_eq _ (ComplexShape.up_mk (i - 1) i (sub_add_cancel i 1))]
  have h2p : step2Hom c (i + 1) i = step1Hom c (i + 1) i - K.d (i + 1) (i + 1 + 1) ≫
      step1Hom c (i + 1 + 1) (i + 1) ≫ step1Hom c (i + 1) i := by
    have h := step2Hom_eq_sub c (i + 1); rwa [add_sub_cancel_right] at h
  have hsq' : (K.d i (i + 1) ≫ step1Hom c (i + 1) i ≫ step1Hom c i (i - 1)) ≫
      K.d (i - 1) i = 0 := by
    rw [c.step1Hom_sq_comm i, assoc, K.d_comp_d (i - 2) (i - 1) i, comp_zero]
  rw [h2p, step2Hom_eq_sub c i]; simp only [comp_sub, sub_comp]
  rw [← assoc (K.d i (i + 1)) (K.d (i + 1) (i + 1 + 1)), K.d_comp_d i (i + 1) (i + 1 + 1),
    zero_comp, sub_zero, hsq', sub_zero, step1Hom_comm_at, idemCompl_def]; simp

private theorem step2Hom_sq (c : PeriodicContraction K L) (i : ZMod n) :
    step2Hom c i (i - 1) ≫ step2Hom c (i - 1) (i - 2) = 0 := by
  rw [step2Hom_eq c (sub_add_cancel i 1), step2Hom_eq c (by ring : (i - 2 : ZMod n) + 1 = i - 1)]
  have hsq : (step1Hom c i (i - 1) ≫ K.d (i - 1) i ≫ step1Hom c i (i - 1)) ≫
      (step1Hom c (i - 1) (i - 2) ≫ K.d (i - 2) (i - 1) ≫ step1Hom c (i - 1) (i - 2)) =
      step1Hom c i (i - 1) ≫ K.d (i - 1) i ≫ ((step1Hom c i (i - 1) ≫
        step1Hom c (i - 1) (i - 2)) ≫ K.d (i - 2) (i - 1)) ≫ step1Hom c (i - 1) (i - 2) := by
    simp only [assoc]
  rw [hsq, ← c.step1Hom_sq_comm i]
  simp only [← assoc, K.d_comp_d (i - 1) i (i + 1), zero_comp, comp_zero]

/-- Explicit two-step Gugenheim–Lambe–Stasheff normalization of a periodic contraction into a
periodic special contraction, preserving `incl` and `proj`. -/
def normalize (c : PeriodicContraction K L) : PeriodicSpecialContraction K L where
  incl := c.incl; proj := c.proj; incl_comp_proj := c.incl_comp_proj
  homotopy := { hom := PeriodicContraction.step2Hom c
                zero := fun _ _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij
                comm := PeriodicContraction.step2Hom_comm c }
  incl_comp_homotopy i := by
    simp only [PeriodicContraction.step2Hom_eq c (sub_add_cancel i 1),
      PeriodicContraction.step1Hom_eq c (sub_add_cancel i 1), ← assoc,
      comp_f_eq_zero c.incl_comp_idemCompl i, zero_comp]
  homotopy_comp_proj i := by
    simp only [PeriodicContraction.step2Hom_eq c (sub_add_cancel i 1),
      PeriodicContraction.step1Hom_eq c (sub_add_cancel i 1), assoc,
      comp_f_eq_zero c.idemCompl_comp_proj (i - 1), comp_zero]
  homotopy_comp_homotopy i := PeriodicContraction.step2Hom_sq c i

@[simp] theorem normalize_incl (c : PeriodicContraction K L) :
    c.normalize.incl = c.incl := by rw [normalize]

@[simp] theorem normalize_proj (c : PeriodicContraction K L) :
    c.normalize.proj = c.proj := by rw [normalize]

/-- Identity periodic contraction on a periodic cochain complex `K`. -/
@[expose] def refl (K : CochainComplex C (ZMod n)) : PeriodicContraction K K where
  incl := 𝟙 K; proj := 𝟙 K; incl_comp_proj := id_comp (𝟙 K)
  homotopy := (Homotopy.refl (𝟙 K)).trans (Homotopy.ofEq (id_comp (𝟙 K)).symm)

@[simp] theorem refl_incl (K : CochainComplex C (ZMod n)) : (refl K).incl = 𝟙 K := rfl

@[simp] theorem refl_proj (K : CochainComplex C (ZMod n)) : (refl K).proj = 𝟙 K := rfl

/-- Vertical composition of periodic contractions. -/
@[expose] def trans {M : CochainComplex C (ZMod n)}
    (c₁ : PeriodicContraction K L) (c₂ : PeriodicContraction L M) : PeriodicContraction K M where
  incl := c₂.incl ≫ c₁.incl; proj := c₁.proj ≫ c₂.proj
  homotopy := c₁.homotopy.trans ((Homotopy.ofEq (by simp only [comp_id])).trans
    (((c₂.homotopy.compLeft c₁.proj).compRight c₁.incl).trans
      (Homotopy.ofEq (by simp only [assoc]))))
  incl_comp_proj := by rw [assoc, ← assoc c₁.incl, c₁.incl_comp_proj, id_comp, c₂.incl_comp_proj]

@[simp] theorem trans_incl {M : CochainComplex C (ZMod n)} (c₁ : PeriodicContraction K L)
    (c₂ : PeriodicContraction L M) : (c₁.trans c₂).incl = c₂.incl ≫ c₁.incl := rfl

@[simp] theorem trans_proj {M : CochainComplex C (ZMod n)} (c₁ : PeriodicContraction K L)
    (c₂ : PeriodicContraction L M) : (c₁.trans c₂).proj = c₁.proj ≫ c₂.proj := rfl

/-- The underlying homotopy equivalence of a periodic contraction. -/
@[expose] def homotopyEquiv (c : PeriodicContraction K L) : HomotopyEquiv L K where
  hom := c.incl; inv := c.proj
  homotopyHomInvId := Homotopy.ofEq c.incl_comp_proj; homotopyInvHomId := c.homotopy.symm

@[simp] theorem homotopyEquiv_hom (c : PeriodicContraction K L) :
    c.homotopyEquiv.hom = c.incl := rfl

@[simp] theorem homotopyEquiv_inv (c : PeriodicContraction K L) :
    c.homotopyEquiv.inv = c.proj := rfl

/-- The inclusion of a periodic contraction is a quasi-isomorphism. -/
theorem quasiIso_incl (c : PeriodicContraction K L) [∀ i, K.HasHomology i]
    [∀ i, L.HasHomology i] : QuasiIso c.incl := c.homotopyEquiv.quasiIso_hom

/-- The projection of a periodic contraction is a quasi-isomorphism. -/
theorem quasiIso_proj (c : PeriodicContraction K L) [∀ i, K.HasHomology i]
    [∀ i, L.HasHomology i] : QuasiIso c.proj := c.homotopyEquiv.quasiIso_inv

/-- Unfold a periodic contraction along `TauCeti.PeriodicComplex.unfoldFunctor C n`. -/
@[expose] noncomputable def unfold (c : PeriodicContraction K L) :
    TauCeti.Contraction ((unfoldFunctor C n).obj K) ((unfoldFunctor C n).obj L) where
  incl := (unfoldFunctor C n).map c.incl; proj := (unfoldFunctor C n).map c.proj
  homotopy := Cochain.ofHomotopy c.homotopy.unfoldPeriodic
  incl_comp_proj := by
    rw [← (unfoldFunctor C n).map_comp, c.incl_comp_proj, (unfoldFunctor C n).map_id]
  δ_homotopy := by
    rw [δ_ofHomotopy, Cochain.ofHom_sub, (unfoldFunctor C n).map_id, (unfoldFunctor C n).map_comp]

@[simp] theorem unfold_incl (c : PeriodicContraction K L) :
    c.unfold.incl = (unfoldFunctor C n).map c.incl := rfl

@[simp] theorem unfold_proj (c : PeriodicContraction K L) :
    c.unfold.proj = (unfoldFunctor C n).map c.proj := rfl

end PeriodicContraction

namespace PeriodicSpecialContraction

variable {K L : CochainComplex C (ZMod n)}

/-- Identity periodic special contraction on `K`. -/
@[expose] def refl (K : CochainComplex C (ZMod n)) : PeriodicSpecialContraction K K where
  __ := PeriodicContraction.refl K
  incl_comp_homotopy _ := by simp [PeriodicContraction.refl]
  homotopy_comp_proj _ := by simp [PeriodicContraction.refl]
  homotopy_comp_homotopy _ := by simp [PeriodicContraction.refl]

@[simp] theorem refl_incl (K : CochainComplex C (ZMod n)) : (refl K).incl = 𝟙 K := rfl

@[simp] theorem refl_proj (K : CochainComplex C (ZMod n)) : (refl K).proj = 𝟙 K := rfl

/-- Vertical composition of periodic special contractions preserves all three side conditions. -/
@[expose] def trans {M : CochainComplex C (ZMod n)}
    (s₁ : PeriodicSpecialContraction K L) (s₂ : PeriodicSpecialContraction L M) :
    PeriodicSpecialContraction K M where
  __ := s₁.toPeriodicContraction.trans s₂.toPeriodicContraction
  incl_comp_homotopy i := by simp only [PeriodicContraction.trans, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Homotopy.compLeft_hom, Homotopy.compRight_hom, HomologicalComplex.comp_f,
    comp_add, Pi.zero_apply, add_zero, zero_add, assoc, reassoc_of% comp_f_eq_id s₁.incl_comp_proj
    i, s₁.incl_comp_homotopy, s₂.incl_comp_homotopy_assoc, zero_comp, comp_zero]
  homotopy_comp_proj i := by simp only [PeriodicContraction.trans, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Homotopy.compLeft_hom, Homotopy.compRight_hom, HomologicalComplex.comp_f,
    add_comp, Pi.zero_apply, add_zero, zero_add, assoc, reassoc_of% comp_f_eq_id s₁.incl_comp_proj
    (i - 1), s₁.homotopy_comp_proj_assoc, s₂.homotopy_comp_proj, zero_comp, comp_zero]
  homotopy_comp_homotopy i := by
    have h12 : (i - 2 : ZMod n) = (i - 1) - 1 := by ring
    simp only [PeriodicContraction.trans, Homotopy.trans_hom, Homotopy.ofEq_hom,
      Homotopy.compLeft_hom, Homotopy.compRight_hom, comp_add, add_comp, Pi.zero_apply, add_zero,
      zero_add, assoc, reassoc_of% comp_f_eq_id s₁.incl_comp_proj (i - 1),
      s₁.homotopy_comp_homotopy, s₁.homotopy_comp_proj_assoc, zero_comp]
    rw [h12, s₁.incl_comp_homotopy, comp_zero, comp_zero, zero_add, ← h12,
      s₂.homotopy_comp_homotopy_assoc, zero_comp, comp_zero]

/-- Normalization leaves an already special periodic contraction unchanged. -/
@[simp] theorem normalize_toPeriodicContraction (s : PeriodicSpecialContraction K L) :
    s.toPeriodicContraction.normalize = s := by
  apply ext_toPeriodicContraction; rcases s with ⟨⟨incl, proj, h, hpi⟩, h1, h2, h3⟩
  refine PeriodicContraction.ext rfl rfl (heq_of_eq (Homotopy.ext ?_))
  ext i j; by_cases hij : j + 1 = i
  · obtain rfl : j = i - 1 := eq_sub_of_add_eq hij
    let c₀ : PeriodicContraction K L := ⟨incl, proj, h, hpi⟩
    have hid1 : c₀.idemCompl.f i ≫ h.hom i (i - 1) = h.hom i (i - 1) := by
      simp [PeriodicContraction.idemCompl_def, c₀, assoc, h1]
    have hid2 : h.hom i (i - 1) ≫ c₀.idemCompl.f (i - 1) = h.hom i (i - 1) := by
      simp [PeriodicContraction.idemCompl_def, c₀, ← assoc, h2]
    change PeriodicContraction.step2Hom c₀ i (i - 1) = h.hom i (i - 1)
    rw [PeriodicContraction.step2Hom_eq c₀ (sub_add_cancel i 1),
      PeriodicContraction.step1Hom_eq c₀ (sub_add_cancel i 1), hid2, hid1]
    have hmul := congrArg (h.hom i (i - 1) ≫ ·) (c₀.comm_at (i - 1)); dsimp only [c₀] at hmul
    rw [sub_add_cancel i 1, show (i - 1 : ZMod n) - 1 = i - 2 from by ring, comp_add, hid2,
      ← assoc (h.hom i (i - 1)) (h.hom (i - 1) (i - 2)), h3, zero_comp, add_zero] at hmul
    exact hmul
  · change (if j + 1 = i then _ else 0) = h.hom i j
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hij, h.zero i j hij]

/-- Unfold a `PeriodicSpecialContraction` to a `TauCeti.SpecialContraction` on `ℤ`-complexes. -/
@[expose] noncomputable def unfoldSpecial (s : PeriodicSpecialContraction K L) :
    TauCeti.SpecialContraction ((unfoldFunctor C n).obj K) ((unfoldFunctor C n).obj L) where
  __ := s.toPeriodicContraction.unfold
  incl_comp_homotopy := by
    ext p q hpq; obtain rfl : p = q + 1 := by lia
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v,
      PeriodicContraction.unfold_incl, unfoldFunctor_map_f]
    have h := s.incl_comp_homotopy ↑(q + 1)
    change s.incl.f ↑(q + 1) ≫ s.homotopy.unfoldPeriodic.hom (q + 1) q = 0
    rw [Homotopy.unfoldPeriodic_hom]
    rwa [show (↑(q + 1) : ZMod n) - 1 = ↑q from by push_cast; ring] at h
  homotopy_comp_proj := by
    ext p q hpq; obtain rfl : p = q + 1 := by lia
    rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v,
      PeriodicContraction.unfold_proj, unfoldFunctor_map_f]
    have h := s.homotopy_comp_proj ↑(q + 1)
    change s.homotopy.unfoldPeriodic.hom (q + 1) q ≫ s.proj.f ↑q = 0
    rw [Homotopy.unfoldPeriodic_hom]
    rwa [show (↑(q + 1) : ZMod n) - 1 = ↑q from by push_cast; ring] at h
  homotopy_comp_homotopy := by
    ext p q hpq; obtain rfl : p = q + 2 := by lia
    rw [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) (q + 2) (q + 1) q (by lia) (by lia),
      Cochain.zero_v]
    have h := s.homotopy_comp_homotopy ↑((q + 1) + 1)
    change s.homotopy.unfoldPeriodic.hom (q + 2) (q + 1) ≫
      s.homotopy.unfoldPeriodic.hom (q + 1) q = 0
    rw [show (q + 2 : ℤ) = (q + 1) + 1 from by lia, Homotopy.unfoldPeriodic_hom,
      Homotopy.unfoldPeriodic_hom]
    rwa [show (↑((q + 1) + 1) : ZMod n) - 1 = ↑(q + 1) from by push_cast; ring,
      show (↑((q + 1) + 1) : ZMod n) - 2 = ↑q from by push_cast; ring] at h

/-- Unfolding commutes with GLS normalization:
`c.normalize.unfoldSpecial = c.unfold.glsNormalize`. -/
theorem unfold_normalize (c : PeriodicContraction K L) :
    c.normalize.unfoldSpecial = c.unfold.glsNormalize := by
  apply TauCeti.SpecialContraction.ext <;> [simp [unfoldSpecial, PeriodicContraction.unfold];
    simp [unfoldSpecial, PeriodicContraction.unfold]; skip]
  apply Cochain.ext; intro p q hpq; obtain rfl : p = q + 1 := by lia
  change c.normalize.homotopy.unfoldPeriodic.hom (q + 1) q =
    c.unfold.glsNormalize.homotopy.v (q + 1) q hpq
  rw [Homotopy.unfoldPeriodic_hom, TauCeti.Contraction.glsNormalize_homotopy,
    TauCeti.Contraction.normalizedHomotopy_def, Cochain.comp_v _ _ (by lia : (-1 : ℤ) + 0 = -1)
      (q + 1) q q (by lia) (add_zero _), Cochain.comp_v _ _ (by lia : (1 : ℤ) + (-1) = 0)
      q (q + 1) q (by lia) (by lia), Cochain.diff_v]
  have hred (a : ℤ) : ((Cochain.ofHom c.unfold.idemCompl).comp
      (c.unfold.homotopy.comp (Cochain.ofHom c.unfold.idemCompl) (add_zero (-1)))
      (zero_add (-1))).v (a + 1) a (by lia) =
      c.idemCompl.f ↑(a + 1) ≫ c.homotopy.hom ↑(a + 1) ↑a ≫ c.idemCompl.f ↑a := by
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
    change c.unfold.idemCompl.f (a + 1) ≫ c.homotopy.unfoldPeriodic.hom (a + 1) a ≫
      c.unfold.idemCompl.f a = _
    rw [Homotopy.unfoldPeriodic_hom, TauCeti.Contraction.idemCompl_def,
      TauCeti.Contraction.idem_def, PeriodicContraction.idemCompl_def]
    simp only [PeriodicContraction.unfold, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.comp_f, unfoldFunctor_map_f]; rfl
  rw [hred q, unfoldFunctor_obj_d_of_add_one_eq C n K rfl]
  change PeriodicContraction.step2Hom c ↑(q + 1) ↑q = _
  rw [PeriodicContraction.step2Hom_eq c (by push_cast; ring),
    PeriodicContraction.step1Hom_eq c (by push_cast; ring)]

end PeriodicSpecialContraction

/-- Two-periodic chain morphism extensionality for `PeriodicContraction` over `ZMod 2`. -/
theorem periodicContraction_hom_ext_two {K L : CochainComplex C (ZMod 2)}
    (c₁ c₂ : PeriodicContraction K L)
    (hi₀ : c₁.incl.f 0 = c₂.incl.f 0) (hi₁ : c₁.incl.f 1 = c₂.incl.f 1)
    (hp₀ : c₁.proj.f 0 = c₂.proj.f 0) (hp₁ : c₁.proj.f 1 = c₂.proj.f 1) :
    c₁.incl = c₂.incl ∧ c₁.proj = c₂.proj :=
  ⟨HomologicalComplex.hom_ext_two hi₀ hi₁, HomologicalComplex.hom_ext_two hp₀ hp₁⟩

section PeriodicBiprod

variable [HasBinaryBiproducts C]

/-- Binary biproduct of two `PeriodicContraction`s on `K ⊞ K'` and `L ⊞ L'`. -/
@[expose] noncomputable def PeriodicContraction.biprod {K L K' L' : CochainComplex C (ZMod n)}
    (c : PeriodicContraction K L) (c' : PeriodicContraction K' L') :
    PeriodicContraction (K ⊞ K') (L ⊞ L') where
  incl := Limits.biprod.map c.incl c'.incl; proj := Limits.biprod.map c.proj c'.proj
  homotopy := (Homotopy.ofEq (by apply Limits.biprod.hom_ext' <;> simp)).trans
    ((((c.homotopy.compLeft Limits.biprod.fst).compRight Limits.biprod.inl).add
      ((c'.homotopy.compLeft Limits.biprod.snd).compRight Limits.biprod.inr)).trans
      (Homotopy.ofEq (by apply Limits.biprod.hom_ext' <;> simp [comp_add])))
  incl_comp_proj := by
    apply Limits.biprod.hom_ext' <;>
      simp [reassoc_of% c.incl_comp_proj, reassoc_of% c'.incl_comp_proj]

/-- Binary biproduct of two `PeriodicSpecialContraction`s on `K ⊞ K'` and `L ⊞ L'`. -/
@[expose] noncomputable def PeriodicSpecialContraction.biprod
    {K L K' L' : CochainComplex C (ZMod n)}
    (s : PeriodicSpecialContraction K L) (s' : PeriodicSpecialContraction K' L') :
    PeriodicSpecialContraction (K ⊞ K') (L ⊞ L') where
  __ := s.toPeriodicContraction.biprod s'.toPeriodicContraction
  incl_comp_homotopy i := by
    simp only [PeriodicContraction.biprod, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
      Homotopy.compLeft_hom, Homotopy.compRight_hom]
    apply HomologicalComplex.biprodX_ext_from (K := L) (L := L')
    · rw [comp_zero, ← HomologicalComplex.comp_f_assoc, Limits.biprod.inl_map,
        HomologicalComplex.comp_f_assoc]; simp [HomologicalComplex.biprod_inl_fst_f_assoc,
          HomologicalComplex.biprod_inl_snd_f_assoc, s.incl_comp_homotopy_assoc]
    · rw [comp_zero, ← HomologicalComplex.comp_f_assoc, Limits.biprod.inr_map,
        HomologicalComplex.comp_f_assoc]; simp [HomologicalComplex.biprod_inr_fst_f_assoc,
          HomologicalComplex.biprod_inr_snd_f_assoc, s'.incl_comp_homotopy_assoc]
  homotopy_comp_proj i := by
    simp only [PeriodicContraction.biprod, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
      Homotopy.compLeft_hom, Homotopy.compRight_hom]
    apply HomologicalComplex.biprodX_ext_to (K := L) (L := L')
    · rw [zero_comp, assoc, ← HomologicalComplex.comp_f, Limits.biprod.map_fst,
        HomologicalComplex.comp_f]; simp [HomologicalComplex.biprod_inl_fst_f_assoc,
          HomologicalComplex.biprod_inr_fst_f_assoc, s.homotopy_comp_proj]
    · rw [zero_comp, assoc, ← HomologicalComplex.comp_f, Limits.biprod.map_snd,
        HomologicalComplex.comp_f]; simp [HomologicalComplex.biprod_inl_snd_f_assoc,
          HomologicalComplex.biprod_inr_snd_f_assoc, s'.homotopy_comp_proj]
  homotopy_comp_homotopy i := by
    simp only [PeriodicContraction.biprod, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
      Homotopy.compLeft_hom, Homotopy.compRight_hom]
    apply HomologicalComplex.biprodX_ext_from (K := K) (L := K') <;>
      apply HomologicalComplex.biprodX_ext_to (K := K) (L := K') <;>
      simp [HomologicalComplex.biprod_inl_fst_f_assoc, HomologicalComplex.biprod_inl_snd_f_assoc,
        HomologicalComplex.biprod_inr_fst_f_assoc, HomologicalComplex.biprod_inr_snd_f_assoc,
        s.homotopy_comp_homotopy_assoc, s'.homotopy_comp_homotopy_assoc]

end PeriodicBiprod

end PeriodicContractionDefs

/-! ### Acyclicity, Mapping Cones, and Periodicity Isomorphisms -/

section PeriodicAcyclicityAndCones

variable {C : Type u} [Category.{v} C]

/-- If the unfolding of `K : CochainComplex C (ZMod n)` contracts onto an acyclic `L`, then `K` is
acyclic. -/
theorem periodicComplex_acyclic_of_contraction [Preadditive C] [CategoryWithHomology C]
    {n : ℕ} (K : CochainComplex C (ZMod n)) (L : CochainComplex C ℤ)
    (c : TauCeti.Contraction ((TauCeti.PeriodicComplex.unfoldFunctor C n).obj K) L)
    (hL : L.Acyclic) : K.Acyclic := by
  rw [← TauCeti.PeriodicComplex.unfoldFunctor_acyclic_iff C n K, acyclic_iff]; intro i
  have _ : QuasiIso c.incl := c.quasiIso_incl
  exact (exactAt_iff_of_quasiIsoAt c.incl i).mp (hL i)

/-- If `K` contracts onto an acyclic periodic complex `L`, then `K` is acyclic. -/
theorem periodicComplex_acyclic_of_periodicContraction [Preadditive C] [CategoryWithHomology C]
    {n : ℕ} (K L : CochainComplex C (ZMod n)) (c : PeriodicContraction K L) (hL : L.Acyclic) :
    K.Acyclic :=
  periodicComplex_acyclic_of_contraction K ((unfoldFunctor C n).obj L) c.unfold
    ((unfoldFunctor_acyclic_iff C n L).mpr hL)

/-- If the unfolding of `K : CochainComplex C (ZMod n)` contracts onto an acyclic `ℤ`-complex `L`,
then `K` belongs to `TauCeti.PeriodicComplex.subcategoryAcyclic C n`. -/
theorem periodicComplex_mem_subcategoryAcyclic_of_contraction [Abelian C]
    {n : ℕ} (K : CochainComplex C (ZMod n)) (L : CochainComplex C ℤ)
    (c : TauCeti.Contraction ((TauCeti.PeriodicComplex.unfoldFunctor C n).obj K) L)
    (hL : L.Acyclic) :
    TauCeti.PeriodicComplex.subcategoryAcyclic C n
      ((HomotopyCategory.quotient C (ComplexShape.up (ZMod n))).obj K) :=
  (TauCeti.PeriodicComplex.quotient_obj_mem_subcategoryAcyclic_iff C n K).mpr
    (periodicComplex_acyclic_of_contraction K L c hL)

section MappingConeContractions

private theorem δ_zero_cone [Preadditive C] [HasZeroObject C] {K : CochainComplex C ℤ}
    (h : ∀ p q : ℤ, K.X p ⟶ K.X q)
    (hc : ∀ p, h p (p - 1) ≫ K.d (p - 1) p + K.d p (p + 1) ≫ h (p + 1) p = 𝟙 (K.X p)) :
    δ (-1) 0 (Cochain.mk fun p q _ ↦ h p q) =
      Cochain.ofHom (𝟙 K - (0 : K ⟶ (0 : CochainComplex C ℤ)) ≫ 0) := by
  apply Cochain.ext₀; intro p
  rw [δ_v (-1) 0 (by lia) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl, Cochain.ofHom_v]
  simpa using hc p

section ConeHomotopies

variable [Preadditive C] [HasBinaryBiproducts C] {K L : CochainComplex C ℤ}

private noncomputable def coneInclHomFun (s : TauCeti.SpecialContraction K L) (p q : ℤ) :
    (homotopyCofiber s.incl).X p ⟶ (homotopyCofiber s.incl).X q :=
  if h : q + 1 = p then homotopyCofiber.sndX s.incl p ≫ (s.proj.f p ≫
    homotopyCofiber.inlX s.incl p q (by rw [ComplexShape.up_Rel]; exact h) +
    s.homotopy.v p q (by lia) ≫ homotopyCofiber.inrX s.incl q) else 0

private theorem coneInclHomFun_eq (s : TauCeti.SpecialContraction K L) {p q : ℤ} (h : q + 1 = p) :
    coneInclHomFun s p q = homotopyCofiber.sndX s.incl p ≫ (s.proj.f p ≫
      homotopyCofiber.inlX s.incl p q (by rw [ComplexShape.up_Rel]; exact h) +
      s.homotopy.v p q (by lia) ≫ homotopyCofiber.inrX s.incl q) := by
  subst h; exact dite_eq_left rfl

private theorem coneInclHomFun_comm (s : TauCeti.SpecialContraction K L) (p : ℤ) :
    coneInclHomFun s p (p - 1) ≫ (homotopyCofiber s.incl).d (p - 1) p +
      (homotopyCofiber s.incl).d p (p + 1) ≫ coneInclHomFun s (p + 1) p =
      𝟙 ((homotopyCofiber s.incl).X p) := by
  have hp1 : (ComplexShape.up ℤ).Rel p (p + 1) := by rw [ComplexShape.up_Rel]
  rw [coneInclHomFun_eq s (sub_add_cancel p 1), coneInclHomFun_eq s rfl]
  apply homotopyCofiber.ext_from_X s.incl (p + 1) p hp1
  · simp only [comp_add, add_comp, assoc]
    rw [homotopyCofiber.inlX_sndX_assoc, homotopyCofiber.inlX_sndX_assoc, zero_comp, zero_comp,
      add_zero, zero_add, ← assoc (homotopyCofiber.inlX s.incl (p + 1) p _)
        ((homotopyCofiber s.incl).d p (p + 1)), ← assoc (homotopyCofiber.inlX s.incl (p + 1) p _)
        ((homotopyCofiber s.incl).d p (p + 1))]
    simp only [homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d s.incl p (p + 1) (p + 1 + 1) hp1 (by rw [ComplexShape.up_Rel])]
    simp only [add_comp, neg_comp, assoc, homotopyCofiber.inlX_sndX_assoc,
      homotopyCofiber.inrX_sndX_assoc, zero_comp, comp_zero, neg_zero, add_zero, zero_add,
      reassoc_of% sc_incl_homotopy s (p + 1) p (by lia),
      reassoc_of% comp_f_eq_id s.incl_comp_proj (p + 1)]
    exact (comp_id _).symm
  · simp only [comp_add, add_comp, assoc]
    rw [homotopyCofiber.inrX_sndX_assoc, homotopyCofiber.inrX_sndX_assoc,
      ← assoc (homotopyCofiber.inrX s.incl p) ((homotopyCofiber s.incl).d p (p + 1)),
      ← assoc (homotopyCofiber.inrX s.incl p) ((homotopyCofiber s.incl).d p (p + 1))]
    simp only [homotopyCofiber_d]
    rw [homotopyCofiber.inrX_d s.incl p (p + 1), homotopyCofiber.inlX_d s.incl (p - 1) p (p + 1)
      (by rw [ComplexShape.up_Rel]; lia) hp1, homotopyCofiber.inrX_d s.incl (p - 1) p]
    simp only [comp_add, comp_neg, assoc, homotopyCofiber.inrX_sndX_assoc]
    have hsp : s.homotopy.v p (p - 1) (by lia) ≫ K.d (p - 1) p +
        K.d p (p + 1) ≫ s.homotopy.v (p + 1) p (by lia) + s.proj.f p ≫ s.incl.f p = 𝟙 (K.X p) := by
      rw [specialContraction_homotopy_eq s p (p - 1) (sub_add_cancel p 1), sub_add_cancel]
    rw [← assoc (s.proj.f p), s.proj.comm p (p + 1), assoc]; simp only [← assoc]
    let a := (K.d p (p + 1) ≫ s.proj.f (p + 1)) ≫ homotopyCofiber.inlX s.incl (p + 1) p hp1
    let b := homotopyCofiber.inrX s.incl p
    have hcancel : -a + (s.proj.f p ≫ s.incl.f p) ≫ b + (s.homotopy.v p (p - 1) (by lia) ≫
        K.d (p - 1) p) ≫ b + (a + (K.d p (p + 1) ≫ s.homotopy.v (p + 1) p (by lia)) ≫ b) =
        𝟙 (K.X p) ≫ b := by rw [← hsp, add_comp, add_comp]; abel
    rw [hcancel, id_comp]; exact (comp_id _).symm

private theorem coneInclHomFun_comp_zero (s : TauCeti.SpecialContraction K L) (p : ℤ) :
    coneInclHomFun s p (p - 1) ≫ coneInclHomFun s (p - 1) (p - 2) = 0 := by
  rw [coneInclHomFun_eq s (sub_add_cancel p 1), coneInclHomFun_eq s (by lia : p - 2 + 1 = p - 1)]
  simp only [comp_add, add_comp, assoc, homotopyCofiber.inlX_sndX_assoc,
    homotopyCofiber.inrX_sndX_assoc, zero_comp, comp_zero, add_zero,
    reassoc_of% sc_homotopy_proj s p (p - 1) (by lia),
    reassoc_of% sc_homotopy_sq s p (p - 1) (p - 2) (by lia) (by lia)]

/-- For a special contraction `s : TauCeti.SpecialContraction K L`, the mapping cone
`homotopyCofiber s.incl` is contractible (`SpecialContraction (homotopyCofiber s.incl) 0`). -/
noncomputable def specialContractionHomotopyCofiberIncl [HasZeroObject C]
    (s : TauCeti.SpecialContraction K L) :
    TauCeti.SpecialContraction (homotopyCofiber s.incl) (0 : CochainComplex C ℤ) where
  incl := 0; proj := 0; homotopy := Cochain.mk fun p q _ ↦ coneInclHomFun s p q
  incl_comp_proj := by ext p; simp
  δ_homotopy := δ_zero_cone _ (coneInclHomFun_comm s)
  incl_comp_homotopy := by simp
  homotopy_comp_proj := by simp
  homotopy_comp_homotopy := by
    ext p q hpq; obtain rfl : q = p - 2 := by lia
    rw [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) p (p - 1) (p - 2) (by lia) (by lia),
      Cochain.zero_v]; exact coneInclHomFun_comp_zero s p

private noncomputable def coneProjHomFun (s : TauCeti.SpecialContraction K L) (p q : ℤ) :
    (homotopyCofiber s.proj).X p ⟶ (homotopyCofiber s.proj).X q :=
  if h : q + 1 = p then
    (-(homotopyCofiber.fstX s.proj p (p + 1) (by rw [ComplexShape.up_Rel]) ≫
        s.homotopy.v (p + 1) p (by lia)) + homotopyCofiber.sndX s.proj p ≫ s.incl.f p) ≫
      homotopyCofiber.inlX s.proj p q (by rw [ComplexShape.up_Rel]; exact h) else 0

private theorem coneProjHomFun_eq (s : TauCeti.SpecialContraction K L) {p q : ℤ} (h : q + 1 = p) :
    coneProjHomFun s p q = (-(homotopyCofiber.fstX s.proj p (p + 1) (by rw [ComplexShape.up_Rel]) ≫
        s.homotopy.v (p + 1) p (by lia)) + homotopyCofiber.sndX s.proj p ≫ s.incl.f p) ≫
      homotopyCofiber.inlX s.proj p q (by rw [ComplexShape.up_Rel]; exact h) := by
  subst h; exact dite_eq_left rfl

private theorem coneProjHomFun_comm (s : TauCeti.SpecialContraction K L) (p : ℤ) :
    coneProjHomFun s p (p - 1) ≫ (homotopyCofiber s.proj).d (p - 1) p +
      (homotopyCofiber s.proj).d p (p + 1) ≫ coneProjHomFun s (p + 1) p =
      𝟙 ((homotopyCofiber s.proj).X p) := by
  have hp1 : (ComplexShape.up ℤ).Rel p (p + 1) := by rw [ComplexShape.up_Rel]
  have hp2 : (ComplexShape.up ℤ).Rel (p + 1) (p + 1 + 1) := by rw [ComplexShape.up_Rel]
  rw [coneProjHomFun_eq s (sub_add_cancel p 1), coneProjHomFun_eq s rfl]
  apply homotopyCofiber.ext_from_X s.proj (p + 1) p hp1
  · simp only [comp_add, add_comp, comp_neg, neg_comp, assoc]
    rw [homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero,
      ← assoc (homotopyCofiber.inlX s.proj (p + 1) p hp1) ((homotopyCofiber s.proj).d p (p + 1)),
      ← assoc (homotopyCofiber.inlX s.proj (p + 1) p hp1) ((homotopyCofiber s.proj).d p (p + 1)),
      homotopyCofiber_d, homotopyCofiber_d, homotopyCofiber.inlX_d s.proj (p - 1) p (p + 1) _ hp1,
      homotopyCofiber.inlX_d s.proj p (p + 1) (p + 1 + 1) hp1 hp2]
    simp only [add_comp, comp_add, comp_neg, neg_comp, neg_neg, assoc,
      homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inrX_fstX_assoc,
      homotopyCofiber.inlX_sndX_assoc, homotopyCofiber.inrX_sndX_assoc, zero_comp, comp_zero,
      neg_zero, add_zero, zero_add, reassoc_of% sc_homotopy_proj s (p + 1) p (by lia)]
    have hsp := specialContraction_homotopy_eq s (p + 1) p rfl; simp only [← assoc]
    rw [← add_comp, ← add_comp, ← add_assoc, hsp, sub_add_cancel, id_comp]; exact (comp_id _).symm
  · simp only [comp_add, add_comp, comp_neg, neg_comp, assoc,
      homotopyCofiber.inrX_fstX_assoc, zero_comp, neg_zero, zero_add, homotopyCofiber_d,
      homotopyCofiber.inrX_d_assoc, homotopyCofiber.inrX_sndX_assoc, comp_zero]
    rw [homotopyCofiber.inlX_d s.proj (p - 1) p (p + 1) _ hp1]; simp only [comp_add, comp_neg]
    rw [← s.incl.comm_assoc p (p + 1), reassoc_of% comp_f_eq_id s.incl_comp_proj p,
      neg_add_cancel_comm]; exact (comp_id _).symm

private theorem coneProjHomFun_comp_zero (s : TauCeti.SpecialContraction K L) (k : ℤ) :
    coneProjHomFun s (k + 1) k ≫ coneProjHomFun s k (k - 1) = 0 := by
  rw [coneProjHomFun_eq s rfl, coneProjHomFun_eq s (sub_add_cancel k 1)]
  simp only [comp_add, add_comp, comp_neg, neg_comp, assoc, homotopyCofiber.inlX_sndX_assoc,
    zero_comp, comp_zero, add_zero]
  rw [← assoc (homotopyCofiber.inlX s.proj (k + 1) k _),
    homotopyCofiber.inlX_fstX s.proj (k + 1) k _, id_comp,
    reassoc_of% sc_incl_homotopy s (k + 1) k (by lia),
    reassoc_of% sc_homotopy_sq s (k + 1 + 1) (k + 1) k (by lia) (by lia)]
  simp only [zero_comp, comp_zero, add_zero, neg_zero]

/-- For a special contraction `s : TauCeti.SpecialContraction K L`, the mapping cone
`homotopyCofiber s.proj` is contractible (`SpecialContraction (homotopyCofiber s.proj) 0`). -/
noncomputable def specialContractionHomotopyCofiberProj [HasZeroObject C]
    (s : TauCeti.SpecialContraction K L) :
    TauCeti.SpecialContraction (homotopyCofiber s.proj) (0 : CochainComplex C ℤ) where
  incl := 0; proj := 0; homotopy := Cochain.mk fun p q _ ↦ coneProjHomFun s p q
  incl_comp_proj := by ext p; simp
  δ_homotopy := δ_zero_cone _ (coneProjHomFun_comm s)
  incl_comp_homotopy := by simp
  homotopy_comp_proj := by simp
  homotopy_comp_homotopy := by
    ext p q hpq; obtain rfl : p = (q + 1) + 1 := by lia
    rw [Cochain.comp_v _ _ (by lia : (-1 : ℤ) + (-1) = -2) ((q + 1) + 1) (q + 1) q (by lia)
      (by lia), Cochain.zero_v]
    have h := coneProjHomFun_comp_zero s (q + 1); rwa [add_sub_cancel_right] at h

end ConeHomotopies

section AbelianCones

variable [Abelian C] {n : ℕ}

/-- If the unfolding of the mapping cone `homotopyCofiber f` of a periodic morphism `f : X ⟶ Y`
contracts onto an acyclic `ℤ`-complex `L`, then `f` is a quasi-isomorphism. -/
theorem contraction_mappingCone_quasiIso {X Y : CochainComplex C (ZMod n)} (f : X ⟶ Y)
    {L : CochainComplex C ℤ}
    (c : TauCeti.Contraction ((unfoldFunctor C n).obj (homotopyCofiber f)) L)
    (hL : L.Acyclic) : QuasiIso f :=
  (TauCeti.PeriodicComplex.quasiIso_iff_acyclic_homotopyCofiber f).mpr
    (periodicComplex_acyclic_of_contraction (homotopyCofiber f) L c hL)

/-- Naturality of the mapping-cone contraction quasi-isomorphism under a commutative square `α`
whose vertical maps are quasi-isomorphisms. -/
theorem contraction_mapArrowHom_mappingCone_quasiIso
    {X Y X' Y' : CochainComplex C (ZMod n)} (f : X ⟶ Y) (g : X' ⟶ Y')
    (α : Arrow.mk f ⟶ Arrow.mk g) [QuasiIso α.left] [QuasiIso α.right] {L : CochainComplex C ℤ}
    (c : TauCeti.Contraction ((unfoldFunctor C n).obj (homotopyCofiber f)) L)
    (hL : L.Acyclic) :
    QuasiIso (homotopyCofiber.mapArrowHom f g (fun j ↦ ⟨j - 1, by simp⟩) α) ∧
      QuasiIso f ∧ QuasiIso g := by
  let φ := homotopyCofiber.mapArrowHom f g (fun j ↦ ⟨j - 1, by simp⟩) α
  have _ : QuasiIso φ := homotopyCofiber.quasiIso_mapArrowHom f g (fun j ↦ ⟨j - 1, by simp⟩) α
  refine ⟨inferInstance, contraction_mappingCone_quasiIso f c hL, ?_⟩
  rw [TauCeti.PeriodicComplex.quasiIso_iff_acyclic_homotopyCofiber, acyclic_iff]; intro i
  exact (exactAt_iff_of_quasiIsoAt φ i).mp
    (periodicComplex_acyclic_of_contraction (homotopyCofiber f) L c hL i)

/-- If the unfolding of a periodic complex `K` contracts onto an acyclic `ℤ`-complex `L`, then the
zero morphism `0 : K ⟶ 0` is a quasi-isomorphism. -/
theorem quasiIso_zero_of_contraction_acyclic (K : CochainComplex C (ZMod n))
    (L : CochainComplex C ℤ) (c : TauCeti.Contraction ((unfoldFunctor C n).obj K) L)
    (hL : L.Acyclic) : QuasiIso (0 : K ⟶ 0) :=
  HomologicalComplex.quasiIso_of_acyclic (0 : K ⟶ 0)
    (periodicComplex_acyclic_of_contraction K L c hL) fun i ↦
      (exactAt_iff_isZero_homology _ i).mpr
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up (ZMod n)) i).map_isZero
          (isZero_zero _))

/-- If `c : PeriodicContraction K L`, then `c.incl` is a quasi-isomorphism. -/
theorem quasiIso_of_periodicContraction_incl {K L : CochainComplex C (ZMod n)}
    (c : PeriodicContraction K L) : QuasiIso c.incl := c.quasiIso_incl

/-- The projection `c.proj` of a `PeriodicContraction K L` is a quasi-isomorphism. -/
theorem quasiIso_of_periodicContraction_proj {K L : CochainComplex C (ZMod n)}
    (c : PeriodicContraction K L) : QuasiIso c.proj := c.quasiIso_proj

end AbelianCones

end MappingConeContractions

section HomologyAndPeriodicityIsos

private noncomputable def periodicHomologyCastIso [HasZeroMorphisms C] [CategoryWithHomology C]
    {n : ℕ} (K : CochainComplex C (ZMod n)) {i j : ZMod n} (h : i = j) :
    K.homology i ≅ K.homology j := eqToIso (by rw [h])

/-- A contraction between unfolded `n`-periodic complexes `(unfoldFunctor C n).obj K` and
`(unfoldFunctor C n).obj L` induces a canonical isomorphism `K.homology i ≅ L.homology i`. -/
noncomputable def periodicComplexHomologyIsoOfContraction [Preadditive C]
    [CategoryWithHomology C] {n : ℕ} (K L : CochainComplex C (ZMod n))
    (c : TauCeti.Contraction ((unfoldFunctor C n).obj K) ((unfoldFunctor C n).obj L))
    (i : ZMod n) : K.homology i ≅ L.homology i :=
  let m := (ZMod.intCast_surjective i).choose; let hm := (ZMod.intCast_surjective i).choose_spec
  periodicHomologyCastIso K hm.symm ≪≫ ((unfoldHomologyIso C n m).app K).symm ≪≫
    c.homotopyEquiv.symm.toHomologyIso m ≪≫
    (unfoldHomologyIso C n m).app L ≪≫ periodicHomologyCastIso L hm

/-- For a short exact sequence `S` whose middle term unfolds to a complex contracting onto an
acyclic `ℤ`-complex `L`, the connecting morphism `hS.δ i j hij` is an isomorphism. -/
theorem periodicShortExact_isIso_δ_of_contraction [Abelian C] {n : ℕ}
    {S : ShortComplex (CochainComplex C (ZMod n))} (hS : S.ShortExact) {L : CochainComplex C ℤ}
    (c : TauCeti.Contraction ((unfoldFunctor C n).obj S.X₂) L) (hL : L.Acyclic)
    (i j : ZMod n) (hij : (ComplexShape.up (ZMod n)).Rel i j) : IsIso (hS.δ i j hij) :=
  let hX₂ := periodicComplex_acyclic_of_contraction S.X₂ L c hL
  hS.isIso_δ i j hij (hX₂ i).isZero_homology (hX₂ j).isZero_homology

/-- Canonical connecting isomorphism `S.X₃.homology i ≅ S.X₁.homology j` for a short exact
sequence of `n`-periodic complexes whose middle term contracts onto an acyclic `ℤ`-complex. -/
noncomputable def periodicShortExactDeltaIsoOfContraction [Abelian C] {n : ℕ}
    {S : ShortComplex (CochainComplex C (ZMod n))} (hS : S.ShortExact) {L : CochainComplex C ℤ}
    (c : TauCeti.Contraction ((unfoldFunctor C n).obj S.X₂) L) (hL : L.Acyclic) (i j : ZMod n)
    (hij : (ComplexShape.up (ZMod n)).Rel i j) : S.X₃.homology i ≅ S.X₁.homology j :=
  @asIso _ _ _ _ (hS.δ i j hij) (periodicShortExact_isIso_δ_of_contraction hS c hL i j hij)

/-- Two-periodic (`ZMod 2`) connecting isomorphism cycle `(H⁰(X₃) ≅ H¹(X₁)) × (H¹(X₃) ≅ H⁰(X₁))`
for a short exact sequence whose middle term contracts onto an acyclic `ℤ`-complex. -/
noncomputable def twoPeriodicShortExactDeltaIsoCycleOfContraction [Abelian C]
    {S : ShortComplex (CochainComplex C (ZMod 2))} (hS : S.ShortExact) {L : CochainComplex C ℤ}
    (c : TauCeti.Contraction ((unfoldFunctor C 2).obj S.X₂) L) (hL : L.Acyclic) :
    (S.X₃.homology 0 ≅ S.X₁.homology 1) × (S.X₃.homology 1 ≅ S.X₁.homology 0) :=
  ⟨periodicShortExactDeltaIsoOfContraction hS c hL 0 1 (by decide),
    periodicShortExactDeltaIsoOfContraction hS c hL 1 0 (by decide)⟩

/-- Suspension homology isomorphism `(X⟦(1 : ℤ)⟧).homology i ≅ X.homology (i + 1)`. -/
noncomputable def periodicConeShiftHomologyIso [Preadditive C] [CategoryWithHomology C] {n : ℕ}
    (X : CochainComplex C (ZMod n)) (i : ZMod n) : (X⟦(1 : ℤ)⟧).homology i ≅ X.homology (i + 1) :=
  ((homologyShiftIso C n 1 i).app X) ≪≫ periodicHomologyCastIso X (by simp [Int.cast_one])

/-- Acyclicity of `homotopyCofiber (𝟙 X)` for `X : CochainComplex C (ZMod n)`. -/
theorem periodicCone_id_acyclic [Preadditive C] [HasBinaryBiproducts C] [CategoryWithHomology C]
    {n : ℕ} (X : CochainComplex C (ZMod n)) : (homotopyCofiber (𝟙 X)).Acyclic :=
  homotopyCofiber.acyclic_id X (fun j ↦ ⟨j - 1, by simp⟩)

/-- Periodicity isomorphism `(X⟦k⟧).homology i ≅ X.homology i` whenever `(k : ZMod n) = 0`. -/
noncomputable def periodicShiftHomologyIsoOfDvd [Preadditive C] [CategoryWithHomology C]
    {n : ℕ} (X : CochainComplex C (ZMod n)) (k : ℤ) (hk : (k : ZMod n) = 0) (i : ZMod n) :
    (X⟦k⟧).homology i ≅ X.homology i :=
  ((homologyShiftIso C n k i).app X) ≪≫ periodicHomologyCastIso X (by simp [hk])

/-- Compression periodicity isomorphism
`(compression n (K⟦k⟧)).homology r ≅ (compression n K).homology r`. -/
noncomputable def compressionPeriodicityHomologyIso [Preadditive C] [CategoryWithHomology C]
    (n : ℕ) (K : CochainComplex C ℤ) [HasCompression n K] (k : ℤ) (hk : (k : ZMod n) = 0)
    (r : ZMod n) : (compression n (K⟦k⟧)).homology r ≅ (compression n K).homology r :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up (ZMod n)) r).mapIso
    (compressionPeriodicityIso n K k hk)

end HomologyAndPeriodicityIsos

end PeriodicAcyclicityAndCones

end PeriodicBridge

/-! ### 4. Concrete `[Nontrivial]` Positive & Negative Witnesses -/

section Witnesses

private theorem zmod2_ite_pos {c : Prop} [Decidable c] (hc : c) {X : ModuleCat.{0} ℤ}
    (f : X ⟶ X) : (if c then f else 0) = f := ite_eq_left_iff.mpr fun h ↦ absurd hc h

private theorem zmod2_ite_neg {c : Prop} [Decidable c] (hc : ¬ c) {X : ModuleCat.{0} ℤ}
    (f : X ⟶ X) : (if c then f else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hc

private theorem punit_hom_eq {f g : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ PUnit} : f = g :=
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src f g

@[reducible] private def zmod2Zero : ZMod 2 := 0

@[reducible] private def zmod2One : ZMod 2 := 1

/-- Concrete two-periodic cochain complex over `ModuleCat.{0} ℤ` with `X 0 = ℤ`, `X 1 = ℤ`,
`d 0 1 = 𝟙 ℤ`, and `d 1 0 = 0`. -/
def twoPeriodicContractibleComplex : CochainComplex (ModuleCat.{0} ℤ) (ZMod 2) where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 0 ∧ j = 1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0
  shape i j hij := by split_ifs with h <;> [exact absurd (by rw [h.1, h.2]; decide) hij; rfl]
  d_comp_d' i j k _ _ := by
    split_ifs with h1 h2 <;> [exact absurd (h1.2.symm.trans h2.1) (by decide);
      exact comp_zero; exact zero_comp; exact zero_comp]

/-- Zero two-periodic cochain complex over `ModuleCat.{0} ℤ` with `PUnit` in every degree. -/
def twoPeriodicZeroComplex : CochainComplex (ModuleCat.{0} ℤ) (ZMod 2) where
  X _ := ModuleCat.of ℤ PUnit; d _ _ := 0

/-- Explicit `PeriodicSpecialContraction` of `twoPeriodicContractibleComplex` onto
`twoPeriodicZeroComplex` with nonzero contracting homotopy. -/
def twoPeriodicContractibleSpecial :
    PeriodicSpecialContraction twoPeriodicContractibleComplex twoPeriodicZeroComplex where
  incl := 0; proj := 0; incl_comp_homotopy _ := zero_comp; homotopy_comp_proj _ := comp_zero
  homotopy :=
    { hom := fun i j ↦ if i = 1 ∧ j = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0
      zero := fun i j hij ↦ by
        split_ifs with h <;> [exact absurd (by rw [h.1, h.2]; decide) hij;
          exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      comm := fun i ↦ by
        rw [dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl),
          prevD_eq _ (ComplexShape.up_mk (i - 1) i (sub_add_cancel i 1))]
        let I := 𝟙 (ModuleCat.of ℤ ℤ)
        change I = (if i = 0 ∧ i + 1 = 1 then I else 0) ≫ (if i + 1 = 1 ∧ i = 0 then I else 0) +
          (if i = 1 ∧ i - 1 = 0 then I else 0) ≫ (if i - 1 = 0 ∧ i = 1 then I else 0) + 0
        rcases i with ⟨_ | _ | n, hi⟩
        · rw [show (⟨0, hi⟩ : ZMod 2) = zmod2Zero from rfl]; dsimp only [I]
          rw [zmod2_ite_pos (by decide), zmod2_ite_pos (by decide), zmod2_ite_neg (by decide),
            zmod2_ite_neg (by decide)]; simp
        · rw [show (⟨1, hi⟩ : ZMod 2) = zmod2One from rfl]; dsimp only [I]
          rw [zmod2_ite_neg (by decide), zmod2_ite_neg (by decide), zmod2_ite_pos (by decide),
            zmod2_ite_pos (by decide)]; simp
        · exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 n)) }
  incl_comp_proj := HomologicalComplex.hom_ext_two punit_hom_eq punit_hom_eq
  homotopy_comp_homotopy i := by
    change (if i = 1 ∧ i - 1 = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫
      (if i - 1 = 1 ∧ i - 2 = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0) = 0
    rcases i with ⟨_ | _ | n, hi⟩
    · rw [show (⟨0, hi⟩ : ZMod 2) = zmod2Zero from rfl, zmod2_ite_neg (by decide), zero_comp]
    · rw [show (⟨1, hi⟩ : ZMod 2) = zmod2One from rfl, zmod2_ite_pos (by decide),
        zmod2_ite_neg (by decide), comp_zero]
    · exact absurd hi (Nat.not_lt.mpr (Nat.le_add_left 2 n))

/-- The homotopy of `twoPeriodicContractibleSpecial` is nonzero (`homotopy.hom 1 0 = 𝟙 ℤ ≠ 0`). -/
theorem twoPeriodicContractibleSpecial_homotopy_ne_zero :
    twoPeriodicContractibleSpecial.homotopy.hom 1 0 ≠ 0 := fun hzero ↦
  absurd (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((zmod2_ite_pos
    (by decide : zmod2One = 1 ∧ zmod2Zero = 0) (𝟙 (ModuleCat.of ℤ ℤ))).symm.trans hzero))
    (1 : ℤ)) (by decide)

/-- Positive witness: `twoPeriodicContractibleComplex` is nontrivial in degrees `0` and `1`,
admits a `PeriodicSpecialContraction` onto `twoPeriodicZeroComplex` with nonzero homotopy, and is
acyclic. -/
theorem exists_nontrivial_periodicSpecialContraction :
    Nontrivial (twoPeriodicContractibleComplex.X 0) ∧
      Nontrivial (twoPeriodicContractibleComplex.X 1) ∧
      twoPeriodicContractibleSpecial.homotopy.hom 1 0 ≠ 0 ∧
      twoPeriodicContractibleComplex.Acyclic := by
  refine ⟨inferInstanceAs (Nontrivial ℤ), inferInstanceAs (Nontrivial ℤ),
    twoPeriodicContractibleSpecial_homotopy_ne_zero,
    periodicComplex_acyclic_of_periodicContraction twoPeriodicContractibleComplex
      twoPeriodicZeroComplex twoPeriodicContractibleSpecial.toPeriodicContraction fun i ↦ ?_⟩
  rw [exactAt_iff_isZero_homology]
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.up (ZMod 2)) i).map_isZero (Limits.IsZero.of_iso (isZero_zero _)
    { hom := 0, inv := 0
      hom_inv_id := HomologicalComplex.hom_ext_two punit_hom_eq punit_hom_eq
      inv_hom_id := (Limits.isZero_zero _).eq_of_src _ _ })

/-- Negative witness: two-periodic complex `twoPeriodicZeroDiffComplex` with `X 0 = ℤ`, `X 1 = ℤ`,
and zero differential `d = 0`. -/
def twoPeriodicZeroDiffComplex : CochainComplex (ModuleCat.{0} ℤ) (ZMod 2) where
  X _ := ModuleCat.of ℤ ℤ; d _ _ := 0

/-- Negative witness: `twoPeriodicZeroDiffComplex` is NOT acyclic, and its unfolding does NOT
admit any contraction onto `0`. -/
theorem not_acyclic_twoPeriodicZeroDiffComplex : ¬ twoPeriodicZeroDiffComplex.Acyclic ∧
    ¬ Nonempty (TauCeti.Contraction
      ((TauCeti.PeriodicComplex.unfoldFunctor (ModuleCat.{0} ℤ) 2).obj
        twoPeriodicZeroDiffComplex) 0) := by
  have hnotAcyclic : ¬ twoPeriodicZeroDiffComplex.Acyclic := fun hAc ↦ by
    have hEx := (HomologicalComplex.exactAt_iff' twoPeriodicZeroDiffComplex 1 0 1
      (ComplexShape.prev_eq' _ (by decide : (ComplexShape.up (ZMod 2)).Rel 1 0))
      (ComplexShape.next_eq' _ (by decide : (ComplexShape.up (ZMod 2)).Rel 0 1))).mp (hAc 0)
    have hz : IsZero (ModuleCat.of ℤ ℤ) := hEx.isZero_X₂ rfl rfl
    exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_src (𝟙 _) 0)) 1)
  refine ⟨hnotAcyclic, fun ⟨c⟩ ↦ hnotAcyclic
    (periodicComplex_acyclic_of_contraction twoPeriodicZeroDiffComplex 0 c fun i ↦ ?_)⟩
  rw [exactAt_iff_isZero_homology]
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i).map_isZero
    (isZero_zero _)

private def witnessDiff : Module.End ℤ (ℤ × ℤ) where
  toFun x := (0, x.1); map_add' _ _ := rfl; map_smul' _ _ := by ext <;> simp

private def witnessSpecial :
    TauCeti.LinearSpecialContraction witnessDiff (0 : Module.End ℤ PUnit.{1}) where
  incl := 0; proj := 0; dM_comp_incl := by ext <;> simp
  proj_comp_dM := rfl; proj_comp_incl := rfl
  homotopy := { toFun := fun x ↦ (x.2, 0), map_add' := fun _ _ ↦ rfl,
                map_smul' := fun _ _ ↦ by ext <;> simp }
  dM_comp_homotopy_add_homotopy_comp_dM := by ext <;> simp [witnessDiff]
  homotopy_comp_incl := rfl; proj_comp_homotopy := rfl; homotopy_comp_homotopy := by ext <;> simp

private def witnessPairPiece : ℤ → Submodule ℤ (ℤ × ℤ)
  | 0 => LinearMap.ker (LinearMap.snd ℤ ℤ ℤ) | 1 => LinearMap.ker (LinearMap.fst ℤ ℤ ℤ) | _ => ⊥

private def witnessPairDecomp : ℤ × ℤ →ₗ[ℤ] DirectSum ℤ fun i : ℤ ↦ ↥(witnessPairPiece i) where
  toFun x := DirectSum.lof ℤ ℤ (fun i : ℤ ↦ ↥(witnessPairPiece i)) 0 ⟨(x.1, 0), rfl⟩ +
    DirectSum.lof ℤ ℤ (fun i : ℤ ↦ ↥(witnessPairPiece i)) 1 ⟨(0, x.2), rfl⟩
  map_add' x y := by
    rw [show (⟨((x + y).1, 0), rfl⟩ : ↥(witnessPairPiece 0)) = ⟨(x.1, 0), rfl⟩ + ⟨(y.1, 0), rfl⟩
        from rfl, show (⟨(0, (x + y).2), rfl⟩ : ↥(witnessPairPiece 1)) =
        ⟨(0, x.2), rfl⟩ + ⟨(0, y.2), rfl⟩ from rfl, map_add, map_add]; abel
  map_smul' r x := by
    rw [show (⟨((r • x).1, 0), rfl⟩ : ↥(witnessPairPiece 0)) = r • ⟨(x.1, 0), rfl⟩
        from by ext <;> simp, show (⟨(0, (r • x).2), rfl⟩ : ↥(witnessPairPiece 1)) =
        r • ⟨(0, x.2), rfl⟩ from by ext <;> simp, map_smul, map_smul, smul_add]; rfl

private theorem witnessPairPiece_isInternal : DirectSum.IsInternal witnessPairPiece :=
  @DirectSum.Decomposition.isInternal _ _ _ _ _ _ _ _
    (DirectSum.Decomposition.ofLinearMap witnessPairPiece witnessPairDecomp
      (LinearMap.ext fun x ↦ by simp [witnessPairDecomp])
      (DirectSum.linearMap_ext ℤ fun i ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ by
        rcases i with (_ | _ | k) | k
        · have hv2 : v.2 = 0 := LinearMap.mem_ker.mp hv
          simp [witnessPairDecomp, DirectSum.lof_eq_of,
            show (⟨(v.1, 0), rfl⟩ : ↥(witnessPairPiece 0)) = ⟨v, hv⟩ from by ext <;> simp [hv2],
            show (⟨(0, v.2), rfl⟩ : ↥(witnessPairPiece 1)) = 0 from by ext <;> simp [hv2]]
        · have hv1 : v.1 = 0 := LinearMap.mem_ker.mp hv
          simp [witnessPairDecomp, DirectSum.lof_eq_of,
            show (⟨(v.1, 0), rfl⟩ : ↥(witnessPairPiece 0)) = 0 from by ext <;> simp [hv1],
            show (⟨(0, v.2), rfl⟩ : ↥(witnessPairPiece 1)) = ⟨v, hv⟩ from by ext <;> simp [hv1]]
        all_goals (obtain rfl : v = 0 := hv; exact (map_zero _).trans (map_zero _).symm)))

private def pairFstBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  { toFun := fun x ↦ x.1 • LinearMap.fst ℤ ℤ ℤ,
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul],
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }

/-- Positive nontrivial witness for `linearSpecialContractionTensor`: tensoring two copies of a
graded integer special contraction on `ℤ × ℤ` onto `0` produces a graded special contraction on
`(ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)` with nonzero homotopy. -/
theorem exists_nontrivial_tensorContraction :
    ∃ (M₁ N₁ M₂ N₂ : Type)
      (_ : AddCommGroup M₁) (_ : Module ℤ M₁) (_ : AddCommGroup N₁) (_ : Module ℤ N₁)
      (_ : AddCommGroup M₂) (_ : Module ℤ M₂) (_ : AddCommGroup N₂) (_ : Module ℤ N₂)
      (dM₁ : Module.End ℤ M₁) (dN₁ : Module.End ℤ N₁)
      (_ : Module.End ℤ M₂) (_ : Module.End ℤ N₂)
      (c : TauCeti.LinearSpecialContraction dM₁ dN₁), Nontrivial M₁ ∧ c.homotopy ≠ 0 := by
  let GM : TauCeti.InternalGrading ℤ (ℤ × ℤ) ℤ := ⟨witnessPairPiece, witnessPairPiece_isInternal⟩
  let GN : TauCeti.InternalGrading ℤ PUnit.{1} ℤ :=
    TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading ℤ PUnit.{1})
  have hh : TauCeti.LinearMap.IsHomogeneous witnessSpecial.homotopy GM.piece GM.piece (-1) := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; rintro ((_ | _ | k) | k) x hx
    · have hx2 : x.2 = 0 := LinearMap.mem_ker.mp hx
      rw [show witnessSpecial.homotopy x = 0 from by ext <;> simp [witnessSpecial, hx2]]
      exact (GM.piece _).zero_mem
    · exact rfl
    all_goals (obtain rfl : x = 0 := hx; rw [map_zero]; exact (GM.piece _).zero_mem)
  let Z2T := (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ); let P1T := PUnit.{1} ⊗[ℤ] PUnit.{1}
  let dM := witnessDiff.rTensor (ℤ × ℤ) +
    witnessDiff.lTensor (ℤ × ℤ) ∘ₗ (GM.koszulTwist 1).rTensor (ℤ × ℤ)
  let dN := (0 : Module.End ℤ PUnit.{1}).rTensor PUnit.{1} +
    (0 : Module.End ℤ PUnit.{1}).lTensor PUnit.{1} ∘ₗ (GN.koszulTwist 1).rTensor PUnit.{1}
  have hiZ : TauCeti.LinearMap.IsHomogeneous witnessSpecial.incl GN.piece GM.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_zero _ _ _
  have hpZ : TauCeti.LinearMap.IsHomogeneous witnessSpecial.proj GM.piece GN.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_zero _ _ _
  have hdZ : TauCeti.LinearMap.IsHomogeneous (0 : Module.End ℤ PUnit.{1}) GN.piece GN.piece 1 :=
    TauCeti.LinearMap.isHomogeneous_zero _ _ _
  let ct := linearSpecialContractionTensor GM GN witnessSpecial witnessSpecial hh hiZ hpZ hdZ
  have hne : (1, 0) ⊗ₜ[ℤ] (1, 0) ≠ (0 : Z2T) := fun h ↦ absurd (by
    simpa [pairFstBilin, TensorProduct.lift.tmul] using
      congrArg (TensorProduct.lift pairFstBilin) h : (1 : ℤ) = 0) (by decide)
  refine ⟨Z2T, P1T, Z2T, P1T, _, _, _, _, _, _, _, _, dM, dN, 0, 0, ct, ⟨⟨_, 0, hne⟩⟩,
    fun hzero ↦ hne ?_⟩
  have h0 := LinearMap.congr_fun ((linearSpecialContractionTensor_homotopy GM GN witnessSpecial
    witnessSpecial hh hiZ hpZ hdZ).symm.trans hzero) ((0, 1) ⊗ₜ[ℤ] (1, 0))
  have hm : (TensorProduct.map (witnessSpecial.incl ∘ₗ witnessSpecial.proj ∘ₗ GM.koszulTwist 1)
      witnessSpecial.homotopy) ((0, 1) ⊗ₜ[ℤ] (1, 0)) = 0 := by
    rw [TensorProduct.map_tmul]; simp [witnessSpecial]
  rw [LinearMap.add_apply, LinearMap.rTensor_tmul, hm, add_zero] at h0
  exact h0.trans (LinearMap.zero_apply _)

end Witnesses

end HomologicalAlgebra.AInfinityContractionInterop
