module

public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExactness
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Cuntz Quasi-Homomorphisms of $C^*$-Algebras and Induced $K$-Theory Maps

This module develops J. Cuntz's formalism of quasi-homomorphisms between (possibly non-unital)
complex $C^*$-algebras and constructs their functorial, homotopy-invariant, and orthogonally
additive homomorphisms on `CStarAlgebra.NonUnitalK0` and `CStarAlgebra.NonUnitalK1`, following
J. Cuntz (*A new look at KK-theory*, K-Theory **1** (1987), 31–51) and B. Blackadar (*K-Theory for
Operator Algebras*, 2nd ed., MSRI Publications **5**, Cambridge University Press, 1998, §17.6).

Given complex $C^*$-algebras $A, J, E$ and an injective $*$-homomorphism $j : J \to^{\star} E$
whose range is a two-sided ideal in $E$, a quasi-homomorphism $\varphi = (\varphi_+, \varphi_-) :
A \to E \trianglerighteq J$ consists of $*$-homomorphisms $\varphi_+, \varphi_- : A \to^{\star} E$
satisfying $\varphi_+(a) - \varphi_-(a) \in \mathrm{range}\,j$ for all $a \in A$. Associated to
$\varphi$ is the closed $C^*$-subalgebra
$$D(\varphi) = \{(a, x) \in A \times E \mid \varphi_+(a) - x \in \mathrm{range}\,j\}$$
fitting into the split short exact sequence
$$0 \longrightarrow J \xrightarrow{\iota_\varphi} D(\varphi) \xrightarrow{\pi_\varphi} A
  \longrightarrow 0$$
with sections $\sigma_+(a) = (a, \varphi_+(a))$ and $\sigma_-(a) = (a, \varphi_-(a))$. Applying the
canonical split-exact retraction on $K_0$ and $K_1$ yields group homomorphisms
$K_0(\varphi) : K_0(A) \to K_0(J)$ and $K_1(\varphi) : K_1(A) \to K_1(J)$.

## Main declarations

- Direct-product and orthogonal $*$-homomorphism $K$-theory (`namespace CStarAlgebra`):
  `CStarAlgebra.nonUnitalK0_map_zero`, `CStarAlgebra.nonUnitalK1_map_zero`,
  `CStarAlgebra.prodDecomposition_nonUnitalK0`, `CStarAlgebra.prodDecomposition_nonUnitalK1`,
  `CStarAlgebra.NonUnitalK0.prodEquiv`, `CStarAlgebra.NonUnitalK1.prodEquiv`,
  `CStarAlgebra.orthogonalSumStarAlgHom`, `CStarAlgebra.nonUnitalK0_map_orthogonalSum`,
  `CStarAlgebra.nonUnitalK1_map_orthogonalSum`.
- Quasi-homomorphisms and the Cuntz double $C^*$-algebra (`CStarAlgebra.QuasiHomomorphism`):
  `CStarAlgebra.QuasiHomomorphism`, `CStarAlgebra.QuasiHomomorphism.ofPair`,
  `CStarAlgebra.QuasiHomomorphism.ofHom`, `CStarAlgebra.QuasiHomomorphism.doubleSubalgebra`,
  `CStarAlgebra.QuasiHomomorphism.isClosed_doubleSubalgebra`,
  `CStarAlgebra.QuasiHomomorphism.DoubleAlgebra`, `CStarAlgebra.QuasiHomomorphism.idealIncl`,
  `CStarAlgebra.QuasiHomomorphism.projFirst`, `CStarAlgebra.QuasiHomomorphism.sectionPos`,
  `CStarAlgebra.QuasiHomomorphism.sectionNeg`.
- Induced $K_0$ and $K_1$ maps, functoriality, homotopy invariance, and orthogonal additivity:
  `CStarAlgebra.QuasiHomomorphism.k0Map`, `CStarAlgebra.QuasiHomomorphism.k1Map`,
  `CStarAlgebra.QuasiHomomorphism.map_idealIncl_k0Map`,
  `CStarAlgebra.QuasiHomomorphism.map_idealIncl_k1Map`,
  `CStarAlgebra.QuasiHomomorphism.k0Map_ofPair`, `CStarAlgebra.QuasiHomomorphism.k1Map_ofPair`,
  `CStarAlgebra.QuasiHomomorphism.k0Map_ofHom`, `CStarAlgebra.QuasiHomomorphism.k1Map_ofHom`,
  `CStarAlgebra.QuasiHomomorphism.compRight`, `CStarAlgebra.QuasiHomomorphism.k0Map_compRight`,
  `CStarAlgebra.QuasiHomomorphism.k1Map_compRight`,
  `CStarAlgebra.QuasiHomomorphism.compLeft`, `CStarAlgebra.QuasiHomomorphism.k0Map_compLeft`,
  `CStarAlgebra.QuasiHomomorphism.k1Map_compLeft`,
  `CStarAlgebra.QuasiHomomorphism.k0Map_eq_of_homotopy`,
  `CStarAlgebra.QuasiHomomorphism.k1Map_eq_of_homotopy`,
  `CStarAlgebra.QuasiHomomorphism.orthogonalAdd`,
  `CStarAlgebra.QuasiHomomorphism.k0Map_orthogonalAdd`,
  `CStarAlgebra.QuasiHomomorphism.k1Map_orthogonalAdd`,
  `CStarAlgebra.QuasiHomomorphism.exists_proper_ideal_nontrivial_k0Map`.

All declarations in this module are proved under standard Lean axioms.
-/

public section
noncomputable section

universe u v w u' v' w'

open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-! ### Direct-Product Decomposition and Orthogonal Additivity on `NonUnitalK0` and `NonUnitalK1` -/

section ProductAndOrthogonal

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

variable (A B) in
/-- First coordinate projection $(a, b) \mapsto a$ as a non-unital $*$-homomorphism. -/
def prodFstStarAlgHom : (A × B) →⋆ₙₐ[ℂ] A where
  toFun p := p.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
lemma prodFstStarAlgHom_apply (p : A × B) : prodFstStarAlgHom A B p = p.1 := by rfl

variable (A B) in
/-- Second coordinate projection $(a, b) \mapsto b$ as a non-unital $*$-homomorphism. -/
def prodSndStarAlgHom : (A × B) →⋆ₙₐ[ℂ] B where
  toFun p := p.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
lemma prodSndStarAlgHom_apply (p : A × B) : prodSndStarAlgHom A B p = p.2 := by rfl

variable (A B) in
/-- Left coordinate inclusion $a \mapsto (a, 0)$ into $A \times B$ as a non-unital
$*$-homomorphism. -/
def prodInlStarAlgHom : A →⋆ₙₐ[ℂ] A × B where
  toFun a := (a, 0)
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_mul' _ _ := Prod.ext rfl (mul_zero 0).symm
  map_star' _ := Prod.ext rfl (star_zero (R := B)).symm

@[simp]
lemma prodInlStarAlgHom_apply (a : A) : prodInlStarAlgHom A B a = (a, 0) := by rfl

variable (A B) in
/-- Right coordinate inclusion $b \mapsto (0, b)$ into $A \times B$ as a non-unital
$*$-homomorphism. -/
def prodInrStarAlgHom : B →⋆ₙₐ[ℂ] A × B where
  toFun b := (0, b)
  map_smul' c _ := Prod.ext (smul_zero c).symm rfl
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_mul' _ _ := Prod.ext (mul_zero 0).symm rfl
  map_star' _ := Prod.ext (star_zero (R := A)).symm rfl

@[simp]
lemma prodInrStarAlgHom_apply (b : B) : prodInrStarAlgHom A B b = (0, b) := by rfl

variable (A) in
/-- Diagonal $*$-homomorphism $a \mapsto (a, a)$ into $A \times A$. -/
def prodDiagStarAlgHom : A →⋆ₙₐ[ℂ] A × A where
  toFun a := (a, a)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
lemma prodDiagStarAlgHom_apply (a : A) : prodDiagStarAlgHom A a = (a, a) := by rfl

variable (A B) in
/-- The zero non-unital $*$-homomorphism induces the zero homomorphism on `NonUnitalK0`. -/
@[simp]
theorem nonUnitalK0_map_zero :
    NonUnitalK0.map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  ext
  rw [NonUnitalK0.val_map, AddMonoidHom.zero_apply, NonUnitalK0.val_zero, starMap_zero_eq]
  have hcomp := orderedK0_map_comp_eq (unitizationInl B) (unitizationFst A)
    ((unitizationInl B).comp (unitizationFst A)) (fun _ ↦ rfl)
  rw [← DFunLike.congr_fun hcomp x.val, AddMonoidHom.comp_apply, x.val_mem, map_zero]

variable (A B) in
/-- The zero non-unital $*$-homomorphism induces the zero homomorphism on `NonUnitalK1`. -/
@[simp]
theorem nonUnitalK1_map_zero :
    NonUnitalK1.map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  refine AddMonoidHom.ext fun x ↦ ?_
  let x' : K1Group (Unitization ℂ A) := x
  change K1Group.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B)) x' = 0
  rw [starMap_zero_eq, K1Group.map_comp, AddMonoidHom.comp_apply,
    NonUnitalK1.k1Group_complex_eq_zero (K1Group.map (unitizationFst A) x'), map_zero]

private lemma prodInl_injective : Function.Injective (prodInlStarAlgHom A B) :=
  fun _ _ h ↦ congrArg Prod.fst h

private lemma prodSnd_comp_inr (b : B) :
    prodSndStarAlgHom A B (prodInrStarAlgHom A B b) = b := rfl

private lemma prod_exact (p : A × B) :
    prodSndStarAlgHom A B p = 0 ↔ p ∈ Set.range (prodInlStarAlgHom A B) := by
  constructor
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- Every class in $K_0(A \times B)$ decomposes as $i_{1*}(p_{1*}(y)) + i_{2*}(p_{2*}(y))$. -/
theorem prodDecomposition_nonUnitalK0 (y : NonUnitalK0 (A × B)) :
    NonUnitalK0.map (prodInlStarAlgHom A B) (NonUnitalK0.map (prodFstStarAlgHom A B) y) +
      NonUnitalK0.map (prodInrStarAlgHom A B) (NonUnitalK0.map (prodSndStarAlgHom A B) y) = y := by
  let r := NonUnitalK0.splitExactRetract (prodInl_injective (A := A) (B := B))
    (prodSnd_comp_inr (A := A) (B := B)) (prod_exact (A := A) (B := B))
  have hspec : NonUnitalK0.map (prodInlStarAlgHom A B) (r y) =
      y - NonUnitalK0.map (prodInrStarAlgHom A B) (NonUnitalK0.map (prodSndStarAlgHom A B) y) :=
    splitExactRetract_spec _ _ _ y
  have hr : r y = NonUnitalK0.map (prodFstStarAlgHom A B) y := by
    have h1 := congrArg (NonUnitalK0.map (prodFstStarAlgHom A B)) hspec
    have hfi : (prodFstStarAlgHom A B).comp (prodInlStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hfr : (prodFstStarAlgHom A B).comp (prodInrStarAlgHom A B) = 0 := by ext; rfl
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hfi, NonUnitalK0.map_id,
      AddMonoidHom.id_apply, map_sub, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      hfr, nonUnitalK0_map_zero, AddMonoidHom.zero_apply, sub_zero] at h1
    exact h1
  rw [← hr, hspec, sub_add_cancel]

/-- Every class in $K_1(A \times B)$ decomposes as $i_{1*}(p_{1*}(y)) + i_{2*}(p_{2*}(y))$. -/
theorem prodDecomposition_nonUnitalK1 (y : NonUnitalK1 (A × B)) :
    NonUnitalK1.map (prodInlStarAlgHom A B) (NonUnitalK1.map (prodFstStarAlgHom A B) y) +
      NonUnitalK1.map (prodInrStarAlgHom A B) (NonUnitalK1.map (prodSndStarAlgHom A B) y) = y := by
  let r := NonUnitalK1.splitExactRetract (prodInl_injective (A := A) (B := B))
    (prodSnd_comp_inr (A := A) (B := B)) (prod_exact (A := A) (B := B))
  have hspec : NonUnitalK1.map (prodInlStarAlgHom A B) (r y) =
      y - NonUnitalK1.map (prodInrStarAlgHom A B) (NonUnitalK1.map (prodSndStarAlgHom A B) y) :=
    splitExactRetract_spec _ _ _ y
  have hr : r y = NonUnitalK1.map (prodFstStarAlgHom A B) y := by
    have h1 := congrArg (NonUnitalK1.map (prodFstStarAlgHom A B)) hspec
    have hfi : (prodFstStarAlgHom A B).comp (prodInlStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hfr : (prodFstStarAlgHom A B).comp (prodInrStarAlgHom A B) = 0 := by ext; rfl
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hfi, NonUnitalK1.map_id,
      AddMonoidHom.id_apply, map_sub, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      hfr, nonUnitalK1_map_zero, AddMonoidHom.zero_apply, sub_zero] at h1
    exact h1
  rw [← hr, hspec, sub_add_cancel]

variable (A B) in
/-- Direct-product isomorphism $K_0(A \times B) \simeq_+ K_0(A) \times K_0(B)$. -/
def NonUnitalK0.prodEquiv :
    NonUnitalK0 (A × B) ≃+ NonUnitalK0 A × NonUnitalK0 B where
  toFun y := (NonUnitalK0.map (prodFstStarAlgHom A B) y,
    NonUnitalK0.map (prodSndStarAlgHom A B) y)
  invFun p := NonUnitalK0.map (prodInlStarAlgHom A B) p.1 +
    NonUnitalK0.map (prodInrStarAlgHom A B) p.2
  left_inv y := prodDecomposition_nonUnitalK0 y
  right_inv p := by
    have hfi : (prodFstStarAlgHom A B).comp (prodInlStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hfr : (prodFstStarAlgHom A B).comp (prodInrStarAlgHom A B) = 0 := by ext; rfl
    have hsi : (prodSndStarAlgHom A B).comp (prodInlStarAlgHom A B) = 0 := by ext; rfl
    have hsr : (prodSndStarAlgHom A B).comp (prodInrStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ B := by ext; rfl
    refine Prod.ext ?_ ?_
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hfi, hfr,
        NonUnitalK0.map_id, nonUnitalK0_map_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, add_zero]
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hsi, hsr,
        NonUnitalK0.map_id, nonUnitalK0_map_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, zero_add]
  map_add' y₁ y₂ := Prod.ext (map_add _ y₁ y₂) (map_add _ y₁ y₂)

@[simp]
lemma NonUnitalK0.prodEquiv_apply_fst (y : NonUnitalK0 (A × B)) :
    (NonUnitalK0.prodEquiv A B y).1 = NonUnitalK0.map (prodFstStarAlgHom A B) y := by rfl

@[simp]
lemma NonUnitalK0.prodEquiv_apply_snd (y : NonUnitalK0 (A × B)) :
    (NonUnitalK0.prodEquiv A B y).2 = NonUnitalK0.map (prodSndStarAlgHom A B) y := by rfl

variable (A B) in
/-- Direct-product isomorphism $K_1(A \times B) \simeq_+ K_1(A) \times K_1(B)$. -/
def NonUnitalK1.prodEquiv :
    NonUnitalK1 (A × B) ≃+ NonUnitalK1 A × NonUnitalK1 B where
  toFun y := (NonUnitalK1.map (prodFstStarAlgHom A B) y,
    NonUnitalK1.map (prodSndStarAlgHom A B) y)
  invFun p := NonUnitalK1.map (prodInlStarAlgHom A B) p.1 +
    NonUnitalK1.map (prodInrStarAlgHom A B) p.2
  left_inv y := prodDecomposition_nonUnitalK1 y
  right_inv p := by
    have hfi : (prodFstStarAlgHom A B).comp (prodInlStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hfr : (prodFstStarAlgHom A B).comp (prodInrStarAlgHom A B) = 0 := by ext; rfl
    have hsi : (prodSndStarAlgHom A B).comp (prodInlStarAlgHom A B) = 0 := by ext; rfl
    have hsr : (prodSndStarAlgHom A B).comp (prodInrStarAlgHom A B) =
        NonUnitalStarAlgHom.id ℂ B := by ext; rfl
    refine Prod.ext ?_ ?_
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hfi, hfr,
        NonUnitalK1.map_id, nonUnitalK1_map_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, add_zero]
    · simp only [map_add, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hsi, hsr,
        NonUnitalK1.map_id, nonUnitalK1_map_zero, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, zero_add]
  map_add' y₁ y₂ := Prod.ext (map_add _ y₁ y₂) (map_add _ y₁ y₂)

@[simp]
lemma NonUnitalK1.prodEquiv_apply_fst (y : NonUnitalK1 (A × B)) :
    (NonUnitalK1.prodEquiv A B y).1 = NonUnitalK1.map (prodFstStarAlgHom A B) y := by rfl

@[simp]
lemma NonUnitalK1.prodEquiv_apply_snd (y : NonUnitalK1 (A × B)) :
    (NonUnitalK1.prodEquiv A B y).2 = NonUnitalK1.map (prodSndStarAlgHom A B) y := by rfl

private def orthogonalCoprodStarAlgHom {α : A →⋆ₙₐ[ℂ] C} {β : B →⋆ₙₐ[ℂ] C}
    (horth : ∀ (a : A) (b : B), α a * β b = 0) : (A × B) →⋆ₙₐ[ℂ] C where
  toFun p := α p.1 + β p.2
  map_smul' c p := by simp [smul_add]
  map_zero' := by simp
  map_add' p q := by
    change α (p.1 + q.1) + β (p.2 + q.2) = (α p.1 + β p.2) + (α q.1 + β q.2)
    rw [map_add, map_add]
    abel
  map_mul' p q := by
    have hrev : ∀ (b : B) (a : A), β b * α a = 0 := fun b a ↦ by
      have h := congrArg star (horth (star a) (star b))
      simpa [star_mul, ← map_star] using h
    change α (p.1 * q.1) + β (p.2 * q.2) = (α p.1 + β p.2) * (α q.1 + β q.2)
    rw [add_mul, mul_add, mul_add, horth, hrev, map_mul, map_mul, add_zero, zero_add]
  map_star' p := by
    change α (star p.1) + β (star p.2) = star (α p.1 + β p.2)
    rw [star_add, map_star, map_star]

/-- Sum $\alpha + \beta : A \to^{\star} C$ of two orthogonal non-unital $*$-homomorphisms
($\alpha(x)\beta(y) = 0$ for all $x, y \in A$). -/
def orthogonalSumStarAlgHom {α β : A →⋆ₙₐ[ℂ] C} (horth : ∀ x y : A, α x * β y = 0) :
    A →⋆ₙₐ[ℂ] C :=
  (orthogonalCoprodStarAlgHom horth).comp (prodDiagStarAlgHom A)

@[simp]
lemma orthogonalSumStarAlgHom_apply {α β : A →⋆ₙₐ[ℂ] C}
    (horth : ∀ x y : A, α x * β y = 0) (a : A) :
    orthogonalSumStarAlgHom horth a = α a + β a := by rfl

/-- Orthogonal additivity of `NonUnitalK0.map`: if $\alpha(x)\beta(y) = 0$ for all $x, y \in A$,
then $K_0(\alpha + \beta) = K_0(\alpha) + K_0(\beta)$. -/
theorem nonUnitalK0_map_orthogonalSum {α β : A →⋆ₙₐ[ℂ] C}
    (horth : ∀ x y : A, α x * β y = 0) :
    NonUnitalK0.map (orthogonalSumStarAlgHom horth) =
      NonUnitalK0.map α + NonUnitalK0.map β := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hdiag : NonUnitalK0.map (prodDiagStarAlgHom A) x =
      NonUnitalK0.map (prodInlStarAlgHom A A) x + NonUnitalK0.map (prodInrStarAlgHom A A) x := by
    have hd := (prodDecomposition_nonUnitalK0 (NonUnitalK0.map (prodDiagStarAlgHom A) x)).symm
    have hf : (prodFstStarAlgHom A A).comp (prodDiagStarAlgHom A) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hs : (prodSndStarAlgHom A A).comp (prodDiagStarAlgHom A) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    simpa [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hf, hs, NonUnitalK0.map_id] using hd
  have hl : (orthogonalCoprodStarAlgHom horth).comp (prodInlStarAlgHom A A) = α := by
    ext a; simp [orthogonalCoprodStarAlgHom]
  have hr : (orthogonalCoprodStarAlgHom horth).comp (prodInrStarAlgHom A A) = β := by
    ext a; simp [orthogonalCoprodStarAlgHom]
  change (NonUnitalK0.map ((orthogonalCoprodStarAlgHom horth).comp (prodDiagStarAlgHom A))) x =
    NonUnitalK0.map α x + NonUnitalK0.map β x
  rw [NonUnitalK0.map_comp, AddMonoidHom.comp_apply, hdiag, map_add,
    ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hl,
    ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hr]

/-- Orthogonal additivity of `NonUnitalK1.map`: if $\alpha(x)\beta(y) = 0$ for all $x, y \in A$,
then $K_1(\alpha + \beta) = K_1(\alpha) + K_1(\beta)$. -/
theorem nonUnitalK1_map_orthogonalSum {α β : A →⋆ₙₐ[ℂ] C}
    (horth : ∀ x y : A, α x * β y = 0) :
    NonUnitalK1.map (orthogonalSumStarAlgHom horth) =
      NonUnitalK1.map α + NonUnitalK1.map β := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hdiag : NonUnitalK1.map (prodDiagStarAlgHom A) x =
      NonUnitalK1.map (prodInlStarAlgHom A A) x + NonUnitalK1.map (prodInrStarAlgHom A A) x := by
    have hd := (prodDecomposition_nonUnitalK1 (NonUnitalK1.map (prodDiagStarAlgHom A) x)).symm
    have hf : (prodFstStarAlgHom A A).comp (prodDiagStarAlgHom A) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    have hs : (prodSndStarAlgHom A A).comp (prodDiagStarAlgHom A) =
        NonUnitalStarAlgHom.id ℂ A := by ext; rfl
    simpa [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hf, hs, NonUnitalK1.map_id] using hd
  have hl : (orthogonalCoprodStarAlgHom horth).comp (prodInlStarAlgHom A A) = α := by
    ext a; simp [orthogonalCoprodStarAlgHom]
  have hr : (orthogonalCoprodStarAlgHom horth).comp (prodInrStarAlgHom A A) = β := by
    ext a; simp [orthogonalCoprodStarAlgHom]
  change (NonUnitalK1.map ((orthogonalCoprodStarAlgHom horth).comp (prodDiagStarAlgHom A))) x =
    NonUnitalK1.map α x + NonUnitalK1.map β x
  rw [NonUnitalK1.map_comp, AddMonoidHom.comp_apply, hdiag, map_add,
    ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hl,
    ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hr]

end ProductAndOrthogonal

/-! ### Cuntz Quasi-Homomorphisms and the Double $C^*$-Algebra -/

/-- A Cuntz quasi-homomorphism $(\varphi_+, \varphi_-) : A \to E \trianglerighteq J$ along an
injective ideal $*$-homomorphism $j : J \to^{\star} E$. -/
structure QuasiHomomorphism (A : Type u) {J : Type v} {E : Type w}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
    (j : J →⋆ₙₐ[ℂ] E) where
  /-- Positive-component $*$-homomorphism $\varphi_+ : A \to^{\star} E$. -/
  homPos : A →⋆ₙₐ[ℂ] E
  /-- Negative-component $*$-homomorphism $\varphi_- : A \to^{\star} E$. -/
  homNeg : A →⋆ₙₐ[ℂ] E
  /-- Injectivity of the ideal embedding $j : J \to^{\star} E$. -/
  injective_ideal : Function.Injective j
  /-- Left-ideal absorption of $\mathrm{range}\,j$ in $E$ (which by $*$-invariance implies
  two-sided ideal absorption). -/
  mul_mem_range_left : ∀ (x : E) (y : J), x * j y ∈ Set.range j
  /-- Difference condition $\varphi_+(a) - \varphi_-(a) \in \mathrm{range}\,j$. -/
  sub_mem_range : ∀ a : A, homPos a - homNeg a ∈ Set.range j

namespace QuasiHomomorphism

section Core

variable {A : Type u} {J : Type v} {E : Type w}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
  {j : J →⋆ₙₐ[ℂ] E}

/-- Two quasi-homomorphisms over the same ideal embedding are equal iff both component
$*$-homomorphisms agree. -/
@[ext]
theorem ext {φ ψ : QuasiHomomorphism A j}
    (hPos : φ.homPos = ψ.homPos) (hNeg : φ.homNeg = ψ.homNeg) : φ = ψ := by
  cases φ; cases ψ; cases hPos; cases hNeg; rfl

/-- Right-ideal absorption $j(y) x \in \mathrm{range}\,j$ deduced from left-ideal absorption and
$*$-invariance. -/
theorem mul_mem_range_right (φ : QuasiHomomorphism A j) (y : J) (x : E) :
    j y * x ∈ Set.range j := by
  obtain ⟨z, hz⟩ := φ.mul_mem_range_left (star x) (star y)
  refine ⟨star z, ?_⟩
  have h := congrArg star hz
  simpa [star_mul, map_star] using h

/-- Quasi-homomorphism $(\sigma_1, \sigma_2) : A \to J \trianglerighteq J$ associated to a pair of
$*$-homomorphisms into $J$ itself ($j = \mathrm{id}_J$). -/
def ofPair (σ₁ σ₂ : A →⋆ₙₐ[ℂ] J) : QuasiHomomorphism A (NonUnitalStarAlgHom.id ℂ J) where
  homPos := σ₁
  homNeg := σ₂
  injective_ideal := Function.injective_id
  mul_mem_range_left x y := ⟨x * y, rfl⟩
  sub_mem_range a := ⟨σ₁ a - σ₂ a, rfl⟩

@[simp]
lemma ofPair_homPos (σ₁ σ₂ : A →⋆ₙₐ[ℂ] J) : (ofPair σ₁ σ₂).homPos = σ₁ := by rfl

@[simp]
lemma ofPair_homNeg (σ₁ σ₂ : A →⋆ₙₐ[ℂ] J) : (ofPair σ₁ σ₂).homNeg = σ₂ := by rfl

/-- Canonical quasi-homomorphism $(\sigma, 0) : A \to J \trianglerighteq J$ associated to a single
$*$-homomorphism $\sigma : A \to^{\star} J$. -/
def ofHom (σ : A →⋆ₙₐ[ℂ] J) : QuasiHomomorphism A (NonUnitalStarAlgHom.id ℂ J) :=
  ofPair σ 0

@[simp]
lemma ofHom_homPos (σ : A →⋆ₙₐ[ℂ] J) : (ofHom σ).homPos = σ := by rfl

@[simp]
lemma ofHom_homNeg (σ : A →⋆ₙₐ[ℂ] J) : (ofHom σ).homNeg = 0 := by rfl

/-- Non-unital $*$-subalgebra $D(\varphi) = \{(a, x) \in A \times E \mid \varphi_+(a) - x \in
\mathrm{range}\,j\}$ of $A \times E$. -/
def doubleSubalgebra (φ : QuasiHomomorphism A j) : NonUnitalStarSubalgebra ℂ (A × E) where
  carrier := {p : A × E | φ.homPos p.1 - p.2 ∈ Set.range j}
  mul_mem' {p q} hp hq := by
    rcases hp with ⟨u, hu⟩
    rcases hq with ⟨v, hv⟩
    change φ.homPos (p.1 * q.1) - p.2 * q.2 ∈ Set.range j
    have hcalc : φ.homPos (p.1 * q.1) - p.2 * q.2 =
        (φ.homPos p.1 - p.2) * φ.homPos q.1 + p.2 * (φ.homPos q.1 - q.2) := by
      rw [map_mul, sub_mul, mul_sub]
      abel
    rw [hcalc, ← hu, ← hv]
    rcases φ.mul_mem_range_right u (φ.homPos q.1) with ⟨w₁, hw₁⟩
    rcases φ.mul_mem_range_left p.2 v with ⟨w₂, hw₂⟩
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩
  zero_mem' := ⟨0, by simp⟩
  add_mem' {p q} hp hq := by
    rcases hp with ⟨u, hu⟩
    rcases hq with ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    change j (u + v) = φ.homPos (p.1 + q.1) - (p.2 + q.2)
    rw [map_add, hu, hv, map_add]
    abel
  smul_mem' c {p} hp := by
    rcases hp with ⟨u, hu⟩
    refine ⟨c • u, ?_⟩
    change j (c • u) = φ.homPos (c • p.1) - c • p.2
    rw [map_smul, map_smul, hu, smul_sub]
  star_mem' {p} hp := by
    rcases hp with ⟨u, hu⟩
    refine ⟨star u, ?_⟩
    change j (star u) = φ.homPos (star p.1) - star p.2
    rw [map_star, map_star, hu, star_sub]

@[simp]
lemma mem_doubleSubalgebra_iff (φ : QuasiHomomorphism A j) {p : A × E} :
    p ∈ φ.doubleSubalgebra ↔ φ.homPos p.1 - p.2 ∈ Set.range j := by rfl

/-- The Cuntz double $*$-subalgebra $D(\varphi) \subseteq A \times E$ is norm-closed. -/
instance isClosed_doubleSubalgebra (φ : QuasiHomomorphism A j) :
    IsClosed (φ.doubleSubalgebra : Set (A × E)) := by
  have hj_iso : Isometry j := NonUnitalStarAlgHom.isometry j φ.injective_ideal
  have hrange : IsClosed (Set.range j) := hj_iso.isUniformInducing.isComplete_range.isClosed
  have hcont : Continuous (fun p : A × E ↦ φ.homPos p.1 - p.2) :=
    ((map_continuous φ.homPos).comp continuous_fst).sub continuous_snd
  exact hrange.preimage hcont

/-- The Cuntz double $C^*$-algebra $D(\varphi)$ of a quasi-homomorphism $\varphi$. -/
abbrev DoubleAlgebra (φ : QuasiHomomorphism A j) : Type (max u w) := φ.doubleSubalgebra

/-- Ideal inclusion $\iota_\varphi : J \to^{\star} D(\varphi)$ sending $y \mapsto (0, j(y))$. -/
def idealIncl (φ : QuasiHomomorphism A j) : J →⋆ₙₐ[ℂ] φ.DoubleAlgebra where
  toFun y := ⟨(0, j y), ⟨-y, by simp⟩⟩
  map_smul' c y := Subtype.ext <| Prod.ext (smul_zero c).symm (map_smul j c y)
  map_zero' := Subtype.ext <| Prod.ext rfl (map_zero j)
  map_add' y₁ y₂ := Subtype.ext <| Prod.ext (add_zero 0).symm (map_add j y₁ y₂)
  map_mul' y₁ y₂ := Subtype.ext <| Prod.ext (mul_zero 0).symm (map_mul j y₁ y₂)
  map_star' y := Subtype.ext <| Prod.ext (star_zero (R := A)).symm (map_star j y)

@[simp]
lemma coe_idealIncl_fst (φ : QuasiHomomorphism A j) (y : J) :
    (φ.idealIncl y : A × E).1 = 0 := by rfl

@[simp]
lemma coe_idealIncl_snd (φ : QuasiHomomorphism A j) (y : J) :
    (φ.idealIncl y : A × E).2 = j y := by rfl

/-- First-coordinate quotient map $\pi_\varphi : D(\varphi) \to^{\star} A$ sending
$(a, x) \mapsto a$. -/
def projFirst (φ : QuasiHomomorphism A j) : φ.DoubleAlgebra →⋆ₙₐ[ℂ] A where
  toFun p := p.1.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
lemma projFirst_apply (φ : QuasiHomomorphism A j) (p : φ.DoubleAlgebra) :
    φ.projFirst p = p.1.1 := by rfl

/-- Positive splitting section $\sigma_+ : A \to^{\star} D(\varphi)$ sending
$a \mapsto (a, \varphi_+(a))$. -/
def sectionPos (φ : QuasiHomomorphism A j) : A →⋆ₙₐ[ℂ] φ.DoubleAlgebra where
  toFun a := ⟨(a, φ.homPos a), ⟨0, by simp⟩⟩
  map_smul' c a := Subtype.ext <| Prod.ext rfl (map_smul φ.homPos c a)
  map_zero' := Subtype.ext <| Prod.ext rfl (map_zero φ.homPos)
  map_add' a₁ a₂ := Subtype.ext <| Prod.ext rfl (map_add φ.homPos a₁ a₂)
  map_mul' a₁ a₂ := Subtype.ext <| Prod.ext rfl (map_mul φ.homPos a₁ a₂)
  map_star' a := Subtype.ext <| Prod.ext rfl (map_star φ.homPos a)

@[simp]
lemma coe_sectionPos_fst (φ : QuasiHomomorphism A j) (a : A) :
    (φ.sectionPos a : A × E).1 = a := by rfl

@[simp]
lemma coe_sectionPos_snd (φ : QuasiHomomorphism A j) (a : A) :
    (φ.sectionPos a : A × E).2 = φ.homPos a := by rfl

/-- Negative splitting section $\sigma_- : A \to^{\star} D(\varphi)$ sending
$a \mapsto (a, \varphi_-(a))$. -/
def sectionNeg (φ : QuasiHomomorphism A j) : A →⋆ₙₐ[ℂ] φ.DoubleAlgebra where
  toFun a := ⟨(a, φ.homNeg a), φ.sub_mem_range a⟩
  map_smul' c a := Subtype.ext <| Prod.ext rfl (map_smul φ.homNeg c a)
  map_zero' := Subtype.ext <| Prod.ext rfl (map_zero φ.homNeg)
  map_add' a₁ a₂ := Subtype.ext <| Prod.ext rfl (map_add φ.homNeg a₁ a₂)
  map_mul' a₁ a₂ := Subtype.ext <| Prod.ext rfl (map_mul φ.homNeg a₁ a₂)
  map_star' a := Subtype.ext <| Prod.ext rfl (map_star φ.homNeg a)

@[simp]
lemma coe_sectionNeg_fst (φ : QuasiHomomorphism A j) (a : A) :
    (φ.sectionNeg a : A × E).1 = a := by rfl

@[simp]
lemma coe_sectionNeg_snd (φ : QuasiHomomorphism A j) (a : A) :
    (φ.sectionNeg a : A × E).2 = φ.homNeg a := by rfl

/-- The ideal inclusion $\iota_\varphi : J \to^{\star} D(\varphi)$ is injective. -/
theorem idealIncl_injective (φ : QuasiHomomorphism A j) : Function.Injective φ.idealIncl :=
  fun _ _ h ↦ φ.injective_ideal (congrArg (fun p : φ.DoubleAlgebra ↦ p.1.2) h)

/-- Positive section splitting identity $\pi_\varphi(\sigma_+(a)) = a$. -/
theorem projFirst_sectionPos (φ : QuasiHomomorphism A j) (a : A) :
    φ.projFirst (φ.sectionPos a) = a := by rfl

/-- Negative section splitting identity $\pi_\varphi(\sigma_-(a)) = a$. -/
theorem projFirst_sectionNeg (φ : QuasiHomomorphism A j) (a : A) :
    φ.projFirst (φ.sectionNeg a) = a := by rfl

/-- Exactness at $D(\varphi)$: $\ker \pi_\varphi = \mathrm{range}\,\iota_\varphi$. -/
theorem projFirst_eq_zero_iff (φ : QuasiHomomorphism A j) (p : φ.DoubleAlgebra) :
    φ.projFirst p = 0 ↔ p ∈ Set.range φ.idealIncl := by
  constructor
  · intro hp
    rcases p with ⟨⟨a, x⟩, u, hu⟩
    change a = 0 at hp
    subst hp
    rw [map_zero, zero_sub] at hu
    refine ⟨-u, Subtype.ext (Prod.ext rfl ?_)⟩
    change j (-u) = x
    rw [map_neg, hu, neg_neg]
  · rintro ⟨y, rfl⟩
    rfl

/-! ### Induced Homomorphisms on $K_0$ and $K_1$ -/

/-- Injectivity of $\iota_{\varphi*}$ on `NonUnitalK0`. -/
theorem map_idealIncl_k0_injective (φ : QuasiHomomorphism A j) :
    Function.Injective (NonUnitalK0.map φ.idealIncl) :=
  NonUnitalK0.splitExact_injective φ.idealIncl_injective φ.projFirst_sectionNeg
    φ.projFirst_eq_zero_iff

/-- Injectivity of $\iota_{\varphi*}$ on `NonUnitalK1`. -/
theorem map_idealIncl_k1_injective (φ : QuasiHomomorphism A j) :
    Function.Injective (NonUnitalK1.map φ.idealIncl) :=
  NonUnitalK1.splitExact_injective φ.idealIncl_injective φ.projFirst_sectionNeg
    φ.projFirst_eq_zero_iff

private lemma map_projFirst_sectionNeg_k0 (φ : QuasiHomomorphism A j) (w : NonUnitalK0 A) :
    NonUnitalK0.map φ.projFirst (NonUnitalK0.map φ.sectionNeg w) = w := by
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
    show φ.projFirst.comp φ.sectionNeg = NonUnitalStarAlgHom.id ℂ A by ext; rfl,
    NonUnitalK0.map_id, AddMonoidHom.id_apply]

private lemma map_projFirst_sectionNeg_k1 (φ : QuasiHomomorphism A j) (w : NonUnitalK1 A) :
    NonUnitalK1.map φ.projFirst (NonUnitalK1.map φ.sectionNeg w) = w := by
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
    show φ.projFirst.comp φ.sectionNeg = NonUnitalStarAlgHom.id ℂ A by ext; rfl,
    NonUnitalK1.map_id, AddMonoidHom.id_apply]

/-- Induced homomorphism $K_0(\varphi) : K_0(A) \to_+ K_0(J)$ of a Cuntz quasi-homomorphism. -/
def k0Map (φ : QuasiHomomorphism A j) : NonUnitalK0 A →+ NonUnitalK0 J :=
  (CStarAlgebra.splitExactRetract (NonUnitalK0.map φ.idealIncl) (NonUnitalK0.map φ.projFirst)
    (NonUnitalK0.map φ.sectionNeg) φ.map_idealIncl_k0_injective φ.map_projFirst_sectionNeg_k0
    (NonUnitalK0.splitExact_ker_eq_range φ.idealIncl_injective φ.projFirst_sectionNeg
      φ.projFirst_eq_zero_iff)).comp (NonUnitalK0.map φ.sectionPos)

/-- Induced homomorphism $K_1(\varphi) : K_1(A) \to_+ K_1(J)$ of a Cuntz quasi-homomorphism. -/
def k1Map (φ : QuasiHomomorphism A j) : NonUnitalK1 A →+ NonUnitalK1 J :=
  (CStarAlgebra.splitExactRetract (NonUnitalK1.map φ.idealIncl) (NonUnitalK1.map φ.projFirst)
    (NonUnitalK1.map φ.sectionNeg) φ.map_idealIncl_k1_injective φ.map_projFirst_sectionNeg_k1
    (NonUnitalK1.splitExact_ker_eq_range φ.idealIncl_injective φ.projFirst_sectionNeg
      φ.projFirst_eq_zero_iff)).comp (NonUnitalK1.map φ.sectionPos)

/-- Characterizing equation $\iota_{\varphi*}(K_0(\varphi)(z)) = \sigma_{+*}(z) - \sigma_{-*}(z)$
in $K_0(D(\varphi))$. -/
theorem map_idealIncl_k0Map (φ : QuasiHomomorphism A j) (z : NonUnitalK0 A) :
    NonUnitalK0.map φ.idealIncl (φ.k0Map z) =
      NonUnitalK0.map φ.sectionPos z - NonUnitalK0.map φ.sectionNeg z := by
  have hp : NonUnitalK0.map φ.projFirst (NonUnitalK0.map φ.sectionPos z) = z := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      show φ.projFirst.comp φ.sectionPos = NonUnitalStarAlgHom.id ℂ A by ext; rfl,
      NonUnitalK0.map_id, AddMonoidHom.id_apply]
  unfold k0Map
  rw [AddMonoidHom.comp_apply, splitExactRetract_spec, hp]

/-- Characterizing equation $\iota_{\varphi*}(K_1(\varphi)(z)) = \sigma_{+*}(z) - \sigma_{-*}(z)$
in $K_1(D(\varphi))$. -/
theorem map_idealIncl_k1Map (φ : QuasiHomomorphism A j) (z : NonUnitalK1 A) :
    NonUnitalK1.map φ.idealIncl (φ.k1Map z) =
      NonUnitalK1.map φ.sectionPos z - NonUnitalK1.map φ.sectionNeg z := by
  have hp : NonUnitalK1.map φ.projFirst (NonUnitalK1.map φ.sectionPos z) = z := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      show φ.projFirst.comp φ.sectionPos = NonUnitalStarAlgHom.id ℂ A by ext; rfl,
      NonUnitalK1.map_id, AddMonoidHom.id_apply]
  unfold k1Map
  rw [AddMonoidHom.comp_apply, splitExactRetract_spec, hp]

/-- On a direct pair $(\sigma_1, \sigma_2) : A \to J \trianglerighteq J$, $K_0(\sigma_1, \sigma_2) =
K_0(\sigma_1) - K_0(\sigma_2)$. -/
@[simp]
theorem k0Map_ofPair (σ₁ σ₂ : A →⋆ₙₐ[ℂ] J) :
    (ofPair σ₁ σ₂).k0Map = NonUnitalK0.map σ₁ - NonUnitalK0.map σ₂ := by
  let sndHom : (ofPair σ₁ σ₂).DoubleAlgebra →⋆ₙₐ[ℂ] J :=
    { toFun := fun p ↦ p.1.2
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  refine AddMonoidHom.ext fun z ↦ ?_
  have h := congrArg (NonUnitalK0.map sndHom) ((ofPair σ₁ σ₂).map_idealIncl_k0Map z)
  have hi : sndHom.comp (ofPair σ₁ σ₂).idealIncl = NonUnitalStarAlgHom.id ℂ J := by ext; rfl
  have hp : sndHom.comp (ofPair σ₁ σ₂).sectionPos = σ₁ := by ext; rfl
  have hn : sndHom.comp (ofPair σ₁ σ₂).sectionNeg = σ₂ := by ext; rfl
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hi, NonUnitalK0.map_id,
    AddMonoidHom.id_apply, map_sub, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hp,
    ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hn] at h
  exact h

/-- On a direct pair $(\sigma_1, \sigma_2) : A \to J \trianglerighteq J$, $K_1(\sigma_1, \sigma_2) =
K_1(\sigma_1) - K_1(\sigma_2)$. -/
@[simp]
theorem k1Map_ofPair (σ₁ σ₂ : A →⋆ₙₐ[ℂ] J) :
    (ofPair σ₁ σ₂).k1Map = NonUnitalK1.map σ₁ - NonUnitalK1.map σ₂ := by
  let sndHom : (ofPair σ₁ σ₂).DoubleAlgebra →⋆ₙₐ[ℂ] J :=
    { toFun := fun p ↦ p.1.2
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  refine AddMonoidHom.ext fun z ↦ ?_
  have h := congrArg (NonUnitalK1.map sndHom) ((ofPair σ₁ σ₂).map_idealIncl_k1Map z)
  have hi : sndHom.comp (ofPair σ₁ σ₂).idealIncl = NonUnitalStarAlgHom.id ℂ J := by ext; rfl
  have hp : sndHom.comp (ofPair σ₁ σ₂).sectionPos = σ₁ := by ext; rfl
  have hn : sndHom.comp (ofPair σ₁ σ₂).sectionNeg = σ₂ := by ext; rfl
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hi, NonUnitalK1.map_id,
    AddMonoidHom.id_apply, map_sub, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hp,
    ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hn] at h
  exact h

/-- On $(\sigma, 0) : A \to J \trianglerighteq J$, $K_0(\sigma, 0) = K_0(\sigma)$. -/
@[simp]
theorem k0Map_ofHom (σ : A →⋆ₙₐ[ℂ] J) : (ofHom σ).k0Map = NonUnitalK0.map σ := by
  simp [ofHom]

/-- On $(\sigma, 0) : A \to J \trianglerighteq J$, $K_1(\sigma, 0) = K_1(\sigma)$. -/
@[simp]
theorem k1Map_ofHom (σ : A →⋆ₙₐ[ℂ] J) : (ofHom σ).k1Map = NonUnitalK1.map σ := by
  simp [ofHom]

/-- A cancelling quasi-homomorphism with $\varphi_+ = \varphi_-$ induces zero on $K_0$. -/
theorem k0Map_eq_zero_of_homPos_eq_homNeg (φ : QuasiHomomorphism A j)
    (h : φ.homPos = φ.homNeg) : φ.k0Map = 0 := by
  refine AddMonoidHom.ext fun z ↦ ?_
  apply φ.map_idealIncl_k0_injective
  have hsec : φ.sectionPos = φ.sectionNeg := by
    ext a
    · rfl
    · exact DFunLike.congr_fun h a
  rw [φ.map_idealIncl_k0Map, hsec, sub_self, AddMonoidHom.zero_apply, map_zero]

/-- A cancelling quasi-homomorphism with $\varphi_+ = \varphi_-$ induces zero on $K_1$. -/
theorem k1Map_eq_zero_of_homPos_eq_homNeg (φ : QuasiHomomorphism A j)
    (h : φ.homPos = φ.homNeg) : φ.k1Map = 0 := by
  refine AddMonoidHom.ext fun z ↦ ?_
  apply φ.map_idealIncl_k1_injective
  have hsec : φ.sectionPos = φ.sectionNeg := by
    ext a
    · rfl
    · exact DFunLike.congr_fun h a
  rw [φ.map_idealIncl_k1Map, hsec, sub_self, AddMonoidHom.zero_apply, map_zero]

end Core

/-! ### Functoriality, Homotopy Invariance, and Orthogonal Additivity -/

section FunctorialityAndHomotopy

variable {B : Type u'} {A : Type u} {J : Type v} {E : Type w} {J' : Type v'} {E' : Type w'}
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra J'] [NonUnitalCStarAlgebra E']
  {j : J →⋆ₙₐ[ℂ] E} {j' : J' →⋆ₙₐ[ℂ] E'}

/-- Pre-composition $\varphi \circ \varepsilon = (\varphi_+ \circ \varepsilon,
\varphi_- \circ \varepsilon) : B \to E \trianglerighteq J$ of a quasi-homomorphism with a
$*$-homomorphism $\varepsilon : B \to^{\star} A$. -/
def compRight (φ : QuasiHomomorphism A j) (ε : B →⋆ₙₐ[ℂ] A) : QuasiHomomorphism B j where
  homPos := φ.homPos.comp ε
  homNeg := φ.homNeg.comp ε
  injective_ideal := φ.injective_ideal
  mul_mem_range_left := φ.mul_mem_range_left
  sub_mem_range b := φ.sub_mem_range (ε b)

@[simp]
lemma compRight_homPos (φ : QuasiHomomorphism A j) (ε : B →⋆ₙₐ[ℂ] A) :
    (φ.compRight ε).homPos = φ.homPos.comp ε := by rfl

@[simp]
lemma compRight_homNeg (φ : QuasiHomomorphism A j) (ε : B →⋆ₙₐ[ℂ] A) :
    (φ.compRight ε).homNeg = φ.homNeg.comp ε := by rfl

/-- Pre-composition functoriality on $K_0$: $K_0(\varphi \circ \varepsilon) =
K_0(\varphi) \circ K_0(\varepsilon)$. -/
theorem k0Map_compRight (φ : QuasiHomomorphism A j) (ε : B →⋆ₙₐ[ℂ] A) :
    (φ.compRight ε).k0Map = φ.k0Map.comp (NonUnitalK0.map ε) := by
  let η : (φ.compRight ε).DoubleAlgebra →⋆ₙₐ[ℂ] φ.DoubleAlgebra :=
    { toFun := fun p ↦ ⟨(ε p.1.1, p.1.2), p.2⟩
      map_smul' := fun c p ↦ Subtype.ext <| Prod.ext (map_smul ε c p.1.1) rfl
      map_zero' := Subtype.ext <| Prod.ext (map_zero ε) rfl
      map_add' := fun p q ↦ Subtype.ext <| Prod.ext (map_add ε p.1.1 q.1.1) rfl
      map_mul' := fun p q ↦ Subtype.ext <| Prod.ext (map_mul ε p.1.1 q.1.1) rfl
      map_star' := fun p ↦ Subtype.ext <| Prod.ext (map_star ε p.1.1) rfl }
  refine AddMonoidHom.ext fun y ↦ ?_
  apply φ.map_idealIncl_k0_injective
  have hηi : η.comp (φ.compRight ε).idealIncl = φ.idealIncl := by
    ext z <;> simp [η]
  have hηp : η.comp (φ.compRight ε).sectionPos = φ.sectionPos.comp ε := by
    ext b <;> rfl
  have hηn : η.comp (φ.compRight ε).sectionNeg = φ.sectionNeg.comp ε := by
    ext b <;> rfl
  have h1 : NonUnitalK0.map φ.idealIncl ((φ.compRight ε).k0Map y) =
      NonUnitalK0.map η (NonUnitalK0.map (φ.compRight ε).idealIncl ((φ.compRight ε).k0Map y)) := by
    rw [← hηi, NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
  have h2 : NonUnitalK0.map η (NonUnitalK0.map (φ.compRight ε).sectionPos y) =
      NonUnitalK0.map φ.sectionPos (NonUnitalK0.map ε y) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hηp,
      NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
  have h3 : NonUnitalK0.map η (NonUnitalK0.map (φ.compRight ε).sectionNeg y) =
      NonUnitalK0.map φ.sectionNeg (NonUnitalK0.map ε y) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hηn,
      NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
  rw [h1, (φ.compRight ε).map_idealIncl_k0Map, map_sub, h2, h3,
    AddMonoidHom.comp_apply, φ.map_idealIncl_k0Map]

/-- Pre-composition functoriality on $K_1$: $K_1(\varphi \circ \varepsilon) =
K_1(\varphi) \circ K_1(\varepsilon)$. -/
theorem k1Map_compRight (φ : QuasiHomomorphism A j) (ε : B →⋆ₙₐ[ℂ] A) :
    (φ.compRight ε).k1Map = φ.k1Map.comp (NonUnitalK1.map ε) := by
  let η : (φ.compRight ε).DoubleAlgebra →⋆ₙₐ[ℂ] φ.DoubleAlgebra :=
    { toFun := fun p ↦ ⟨(ε p.1.1, p.1.2), p.2⟩
      map_smul' := fun c p ↦ Subtype.ext <| Prod.ext (map_smul ε c p.1.1) rfl
      map_zero' := Subtype.ext <| Prod.ext (map_zero ε) rfl
      map_add' := fun p q ↦ Subtype.ext <| Prod.ext (map_add ε p.1.1 q.1.1) rfl
      map_mul' := fun p q ↦ Subtype.ext <| Prod.ext (map_mul ε p.1.1 q.1.1) rfl
      map_star' := fun p ↦ Subtype.ext <| Prod.ext (map_star ε p.1.1) rfl }
  refine AddMonoidHom.ext fun y ↦ ?_
  apply φ.map_idealIncl_k1_injective
  have hηi : η.comp (φ.compRight ε).idealIncl = φ.idealIncl := by
    ext z <;> simp [η]
  have hηp : η.comp (φ.compRight ε).sectionPos = φ.sectionPos.comp ε := by
    ext b <;> rfl
  have hηn : η.comp (φ.compRight ε).sectionNeg = φ.sectionNeg.comp ε := by
    ext b <;> rfl
  have h1 : NonUnitalK1.map φ.idealIncl ((φ.compRight ε).k1Map y) =
      NonUnitalK1.map η (NonUnitalK1.map (φ.compRight ε).idealIncl ((φ.compRight ε).k1Map y)) := by
    rw [← hηi, NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
  have h2 : NonUnitalK1.map η (NonUnitalK1.map (φ.compRight ε).sectionPos y) =
      NonUnitalK1.map φ.sectionPos (NonUnitalK1.map ε y) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hηp,
      NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
  have h3 : NonUnitalK1.map η (NonUnitalK1.map (φ.compRight ε).sectionNeg y) =
      NonUnitalK1.map φ.sectionNeg (NonUnitalK1.map ε y) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hηn,
      NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
  rw [h1, (φ.compRight ε).map_idealIncl_k1Map, map_sub, h2, h3,
    AddMonoidHom.comp_apply, φ.map_idealIncl_k1Map]

/-- Post-composition $(\eta_E \circ \varphi_+, \eta_E \circ \varphi_-) :
A \to E' \trianglerighteq J'$
along an ideal-preserving $*$-homomorphism pair $(\eta_J : J \to^{\star} J',
\eta_E : E \to^{\star} E')$ satisfying $\eta_E \circ j = j' \circ \eta_J$. -/
def compLeft (φ : QuasiHomomorphism A j) (ηJ : J →⋆ₙₐ[ℂ] J') (ηE : E →⋆ₙₐ[ℂ] E')
    (hcomm : ∀ y : J, ηE (j y) = j' (ηJ y))
    (hj'_inj : Function.Injective j')
    (hj'_ideal : ∀ (x : E') (y : J'), x * j' y ∈ Set.range j') :
    QuasiHomomorphism A j' where
  homPos := ηE.comp φ.homPos
  homNeg := ηE.comp φ.homNeg
  injective_ideal := hj'_inj
  mul_mem_range_left := hj'_ideal
  sub_mem_range a := by
    obtain ⟨u, hu⟩ := φ.sub_mem_range a
    refine ⟨ηJ u, ?_⟩
    change j' (ηJ u) = ηE (φ.homPos a) - ηE (φ.homNeg a)
    rw [← hcomm u, ← map_sub, hu]

@[simp]
lemma compLeft_homPos (φ : QuasiHomomorphism A j) (ηJ : J →⋆ₙₐ[ℂ] J') (ηE : E →⋆ₙₐ[ℂ] E')
    (hcomm : ∀ y : J, ηE (j y) = j' (ηJ y)) (hj'_inj : Function.Injective j')
    (hj'_ideal : ∀ (x : E') (y : J'), x * j' y ∈ Set.range j') :
    (φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal).homPos = ηE.comp φ.homPos := by rfl

@[simp]
lemma compLeft_homNeg (φ : QuasiHomomorphism A j) (ηJ : J →⋆ₙₐ[ℂ] J') (ηE : E →⋆ₙₐ[ℂ] E')
    (hcomm : ∀ y : J, ηE (j y) = j' (ηJ y)) (hj'_inj : Function.Injective j')
    (hj'_ideal : ∀ (x : E') (y : J'), x * j' y ∈ Set.range j') :
    (φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal).homNeg = ηE.comp φ.homNeg := by rfl

/-- Post-composition functoriality on $K_0$: $K_0(\eta_E \circ \varphi) =
K_0(\eta_J) \circ K_0(\varphi)$. -/
theorem k0Map_compLeft (φ : QuasiHomomorphism A j) (ηJ : J →⋆ₙₐ[ℂ] J') (ηE : E →⋆ₙₐ[ℂ] E')
    (hcomm : ∀ y : J, ηE (j y) = j' (ηJ y)) (hj'_inj : Function.Injective j')
    (hj'_ideal : ∀ (x : E') (y : J'), x * j' y ∈ Set.range j') :
    (φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal).k0Map =
      (NonUnitalK0.map ηJ).comp φ.k0Map := by
  let ψ := φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal
  let Θ : φ.DoubleAlgebra →⋆ₙₐ[ℂ] ψ.DoubleAlgebra :=
    { toFun := fun p ↦ ⟨(p.1.1, ηE p.1.2), by
        obtain ⟨u, hu⟩ := p.2
        exact ⟨ηJ u, by
          change j' (ηJ u) = ηE (φ.homPos p.1.1) - ηE p.1.2
          rw [← hcomm u, ← map_sub, hu]⟩⟩
      map_smul' := fun c p ↦ Subtype.ext <| Prod.ext rfl (map_smul ηE c p.1.2)
      map_zero' := Subtype.ext <| Prod.ext rfl (map_zero ηE)
      map_add' := fun p q ↦ Subtype.ext <| Prod.ext rfl (map_add ηE p.1.2 q.1.2)
      map_mul' := fun p q ↦ Subtype.ext <| Prod.ext rfl (map_mul ηE p.1.2 q.1.2)
      map_star' := fun p ↦ Subtype.ext <| Prod.ext rfl (map_star ηE p.1.2) }
  refine AddMonoidHom.ext fun z ↦ ?_
  apply ψ.map_idealIncl_k0_injective
  have hΘi : Θ.comp φ.idealIncl = ψ.idealIncl.comp ηJ := by
    ext y
    · rfl
    · exact hcomm y
  have hΘp : Θ.comp φ.sectionPos = ψ.sectionPos := by ext a <;> rfl
  have hΘn : Θ.comp φ.sectionNeg = ψ.sectionNeg := by ext a <;> rfl
  have h1 : NonUnitalK0.map ψ.sectionPos z =
      NonUnitalK0.map Θ (NonUnitalK0.map φ.sectionPos z) := by
    rw [← hΘp, NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
  have h2 : NonUnitalK0.map ψ.sectionNeg z =
      NonUnitalK0.map Θ (NonUnitalK0.map φ.sectionNeg z) := by
    rw [← hΘn, NonUnitalK0.map_comp, AddMonoidHom.comp_apply]
  have h3 : NonUnitalK0.map Θ (NonUnitalK0.map φ.idealIncl (φ.k0Map z)) =
      NonUnitalK0.map ψ.idealIncl ((NonUnitalK0.map ηJ).comp φ.k0Map z) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hΘi,
      NonUnitalK0.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  rw [ψ.map_idealIncl_k0Map, h1, h2, ← map_sub, ← φ.map_idealIncl_k0Map, h3]

/-- Post-composition functoriality on $K_1$: $K_1(\eta_E \circ \varphi) =
K_1(\eta_J) \circ K_1(\varphi)$. -/
theorem k1Map_compLeft (φ : QuasiHomomorphism A j) (ηJ : J →⋆ₙₐ[ℂ] J') (ηE : E →⋆ₙₐ[ℂ] E')
    (hcomm : ∀ y : J, ηE (j y) = j' (ηJ y)) (hj'_inj : Function.Injective j')
    (hj'_ideal : ∀ (x : E') (y : J'), x * j' y ∈ Set.range j') :
    (φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal).k1Map =
      (NonUnitalK1.map ηJ).comp φ.k1Map := by
  let ψ := φ.compLeft ηJ ηE hcomm hj'_inj hj'_ideal
  let Θ : φ.DoubleAlgebra →⋆ₙₐ[ℂ] ψ.DoubleAlgebra :=
    { toFun := fun p ↦ ⟨(p.1.1, ηE p.1.2), by
        obtain ⟨u, hu⟩ := p.2
        exact ⟨ηJ u, by
          change j' (ηJ u) = ηE (φ.homPos p.1.1) - ηE p.1.2
          rw [← hcomm u, ← map_sub, hu]⟩⟩
      map_smul' := fun c p ↦ Subtype.ext <| Prod.ext rfl (map_smul ηE c p.1.2)
      map_zero' := Subtype.ext <| Prod.ext rfl (map_zero ηE)
      map_add' := fun p q ↦ Subtype.ext <| Prod.ext rfl (map_add ηE p.1.2 q.1.2)
      map_mul' := fun p q ↦ Subtype.ext <| Prod.ext rfl (map_mul ηE p.1.2 q.1.2)
      map_star' := fun p ↦ Subtype.ext <| Prod.ext rfl (map_star ηE p.1.2) }
  refine AddMonoidHom.ext fun z ↦ ?_
  apply ψ.map_idealIncl_k1_injective
  have hΘi : Θ.comp φ.idealIncl = ψ.idealIncl.comp ηJ := by
    ext y
    · rfl
    · exact hcomm y
  have hΘp : Θ.comp φ.sectionPos = ψ.sectionPos := by ext a <;> rfl
  have hΘn : Θ.comp φ.sectionNeg = ψ.sectionNeg := by ext a <;> rfl
  have h1 : NonUnitalK1.map ψ.sectionPos z =
      NonUnitalK1.map Θ (NonUnitalK1.map φ.sectionPos z) := by
    rw [← hΘp, NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
  have h2 : NonUnitalK1.map ψ.sectionNeg z =
      NonUnitalK1.map Θ (NonUnitalK1.map φ.sectionNeg z) := by
    rw [← hΘn, NonUnitalK1.map_comp, AddMonoidHom.comp_apply]
  have h3 : NonUnitalK1.map Θ (NonUnitalK1.map φ.idealIncl (φ.k1Map z)) =
      NonUnitalK1.map ψ.idealIncl ((NonUnitalK1.map ηJ).comp φ.k1Map z) := by
    rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hΘi,
      NonUnitalK1.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  rw [ψ.map_idealIncl_k1Map, h1, h2, ← map_sub, ← φ.map_idealIncl_k1Map, h3]

private def evalContinuousStarAlgHom (D : Type*) [NonUnitalCStarAlgebra D] (t : unitInterval) :
    C(unitInterval, D) →⋆ₙₐ[ℂ] D where
  toFun f := f t
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

private def mapContinuousStarAlgHom {D₁ D₂ : Type*}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂] (η : D₁ →⋆ₙₐ[ℂ] D₂) :
    C(unitInterval, D₁) →⋆ₙₐ[ℂ] C(unitInterval, D₂) where
  toFun f := ⟨fun t ↦ η (f t), (map_continuous η).comp f.continuous⟩
  map_smul' c f := ContinuousMap.ext fun t ↦ map_smul η c (f t)
  map_zero' := ContinuousMap.ext fun _ ↦ map_zero η
  map_add' f g := ContinuousMap.ext fun t ↦ map_add η (f t) (g t)
  map_mul' f g := ContinuousMap.ext fun t ↦ map_mul η (f t) (g t)
  map_star' f := ContinuousMap.ext fun t ↦ map_star η (f t)

private lemma eval_comp_mapContinuous {D₁ D₂ : Type*}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂] (η : D₁ →⋆ₙₐ[ℂ] D₂)
    (t : unitInterval) (g : C(unitInterval, D₁)) :
    evalContinuousStarAlgHom D₂ t (mapContinuousStarAlgHom η g) =
      η (evalContinuousStarAlgHom D₁ t g) := rfl

private def liftPathQuasiHomomorphism (H : unitInterval → QuasiHomomorphism A j)
    (hPos : ∀ a : A, Continuous fun t ↦ (H t).homPos a)
    (hNeg : ∀ a : A, Continuous fun t ↦ (H t).homNeg a) :
    QuasiHomomorphism A (mapContinuousStarAlgHom j) where
  homPos :=
    { toFun := fun a ↦ ⟨fun t ↦ (H t).homPos a, hPos a⟩
      map_smul' := fun c a ↦ ContinuousMap.ext fun t ↦ map_smul (H t).homPos c a
      map_zero' := ContinuousMap.ext fun t ↦ map_zero (H t).homPos
      map_add' := fun a b ↦ ContinuousMap.ext fun t ↦ map_add (H t).homPos a b
      map_mul' := fun a b ↦ ContinuousMap.ext fun t ↦ map_mul (H t).homPos a b
      map_star' := fun a ↦ ContinuousMap.ext fun t ↦ map_star (H t).homPos a }
  homNeg :=
    { toFun := fun a ↦ ⟨fun t ↦ (H t).homNeg a, hNeg a⟩
      map_smul' := fun c a ↦ ContinuousMap.ext fun t ↦ map_smul (H t).homNeg c a
      map_zero' := ContinuousMap.ext fun t ↦ map_zero (H t).homNeg
      map_add' := fun a b ↦ ContinuousMap.ext fun t ↦ map_add (H t).homNeg a b
      map_mul' := fun a b ↦ ContinuousMap.ext fun t ↦ map_mul (H t).homNeg a b
      map_star' := fun a ↦ ContinuousMap.ext fun t ↦ map_star (H t).homNeg a }
  injective_ideal := fun f g hfg ↦ ContinuousMap.ext fun t ↦
    (H 0).injective_ideal (ContinuousMap.congr_fun hfg t)
  mul_mem_range_left := fun f g ↦ by
    have hj_iso : Isometry j := NonUnitalStarAlgHom.isometry j (H 0).injective_ideal
    choose u hu using fun t ↦ (H 0).mul_mem_range_left (f t) (g t)
    have hu_cont : Continuous u := by
      rw [hj_iso.isUniformInducing.isInducing.continuous_iff]
      have heq : (j ∘ u) = fun t ↦ f t * j (g t) := funext hu
      rw [heq]
      exact f.continuous.mul ((map_continuous j).comp g.continuous)
    exact ⟨⟨u, hu_cont⟩, ContinuousMap.ext hu⟩
  sub_mem_range := fun a ↦ by
    have hj_iso : Isometry j := NonUnitalStarAlgHom.isometry j (H 0).injective_ideal
    choose u hu using fun t ↦ (H t).sub_mem_range a
    have hu_cont : Continuous u := by
      rw [hj_iso.isUniformInducing.isInducing.continuous_iff]
      have heq : (j ∘ u) = fun t ↦ (H t).homPos a - (H t).homNeg a := funext hu
      rw [heq]
      exact (hPos a).sub (hNeg a)
    exact ⟨⟨u, hu_cont⟩, ContinuousMap.ext hu⟩

/-- Homotopy invariance of `k0Map`: if $t \mapsto (\varphi_+^t, \varphi_-^t)$ is a pointwise
continuous path of quasi-homomorphisms on $[0, 1]$, then $K_0(\varphi^0) = K_0(\varphi^1)$. -/
theorem k0Map_eq_of_homotopy (H : unitInterval → QuasiHomomorphism A j)
    (hPos : ∀ a : A, Continuous fun t ↦ (H t).homPos a)
    (hNeg : ∀ a : A, Continuous fun t ↦ (H t).homNeg a) :
    (H 0).k0Map = (H 1).k0Map := by
  let Φ := liftPathQuasiHomomorphism H hPos hNeg
  have hev : ∀ t : unitInterval, H t = Φ.compLeft (evalContinuousStarAlgHom J t)
      (evalContinuousStarAlgHom E t) (eval_comp_mapContinuous j t) (H 0).injective_ideal
      (H 0).mul_mem_range_left := fun t ↦ by ext <;> rfl
  have h01 : NonUnitalK0.map (evalContinuousStarAlgHom J 0) =
      NonUnitalK0.map (evalContinuousStarAlgHom J 1) :=
    NonUnitalK0.map_eq_of_homotopy (fun f ↦ f.continuous)
  have h0 := Φ.k0Map_compLeft (evalContinuousStarAlgHom J 0) (evalContinuousStarAlgHom E 0)
    (eval_comp_mapContinuous j 0) (H 0).injective_ideal (H 0).mul_mem_range_left
  have h1 := Φ.k0Map_compLeft (evalContinuousStarAlgHom J 1) (evalContinuousStarAlgHom E 1)
    (eval_comp_mapContinuous j 1) (H 0).injective_ideal (H 0).mul_mem_range_left
  rw [congrArg k0Map (hev 0), h0, h01, ← h1, ← congrArg k0Map (hev 1)]

/-- Homotopy invariance of `k1Map`: if $t \mapsto (\varphi_+^t, \varphi_-^t)$ is a pointwise
continuous path of quasi-homomorphisms on $[0, 1]$, then $K_1(\varphi^0) = K_1(\varphi^1)$. -/
theorem k1Map_eq_of_homotopy (H : unitInterval → QuasiHomomorphism A j)
    (hPos : ∀ a : A, Continuous fun t ↦ (H t).homPos a)
    (hNeg : ∀ a : A, Continuous fun t ↦ (H t).homNeg a) :
    (H 0).k1Map = (H 1).k1Map := by
  let Φ := liftPathQuasiHomomorphism H hPos hNeg
  have hev : ∀ t : unitInterval, H t = Φ.compLeft (evalContinuousStarAlgHom J t)
      (evalContinuousStarAlgHom E t) (eval_comp_mapContinuous j t) (H 0).injective_ideal
      (H 0).mul_mem_range_left := fun t ↦ by ext <;> rfl
  have h01 : NonUnitalK1.map (evalContinuousStarAlgHom J 0) =
      NonUnitalK1.map (evalContinuousStarAlgHom J 1) :=
    NonUnitalK1.map_eq_of_homotopy (fun f ↦ f.continuous)
  have h0 := Φ.k1Map_compLeft (evalContinuousStarAlgHom J 0) (evalContinuousStarAlgHom E 0)
    (eval_comp_mapContinuous j 0) (H 0).injective_ideal (H 0).mul_mem_range_left
  have h1 := Φ.k1Map_compLeft (evalContinuousStarAlgHom J 1) (evalContinuousStarAlgHom E 1)
    (eval_comp_mapContinuous j 1) (H 0).injective_ideal (H 0).mul_mem_range_left
  rw [congrArg k1Map (hev 0), h0, h01, ← h1, ← congrArg k1Map (hev 1)]

/-- Orthogonal sum $(\varphi_+ + \psi_+, \varphi_- + \psi_-)$ of two orthogonal
quasi-homomorphisms $\varphi, \psi : A \to E \trianglerighteq J$. -/
def orthogonalAdd (φ ψ : QuasiHomomorphism A j)
    (horthPos : ∀ x y : A, φ.homPos x * ψ.homPos y = 0)
    (horthNeg : ∀ x y : A, φ.homNeg x * ψ.homNeg y = 0) : QuasiHomomorphism A j where
  homPos := orthogonalSumStarAlgHom horthPos
  homNeg := orthogonalSumStarAlgHom horthNeg
  injective_ideal := φ.injective_ideal
  mul_mem_range_left := φ.mul_mem_range_left
  sub_mem_range a := by
    obtain ⟨u, hu⟩ := φ.sub_mem_range a
    obtain ⟨v, hv⟩ := ψ.sub_mem_range a
    refine ⟨u + v, ?_⟩
    change j (u + v) = (φ.homPos a + ψ.homPos a) - (φ.homNeg a + ψ.homNeg a)
    rw [map_add, hu, hv]
    abel

@[simp]
lemma orthogonalAdd_homPos_apply (φ ψ : QuasiHomomorphism A j)
    (horthPos : ∀ x y : A, φ.homPos x * ψ.homPos y = 0)
    (horthNeg : ∀ x y : A, φ.homNeg x * ψ.homNeg y = 0) (a : A) :
    (φ.orthogonalAdd ψ horthPos horthNeg).homPos a = φ.homPos a + ψ.homPos a := by rfl

@[simp]
lemma orthogonalAdd_homNeg_apply (φ ψ : QuasiHomomorphism A j)
    (horthPos : ∀ x y : A, φ.homPos x * ψ.homPos y = 0)
    (horthNeg : ∀ x y : A, φ.homNeg x * ψ.homNeg y = 0) (a : A) :
    (φ.orthogonalAdd ψ horthPos horthNeg).homNeg a = φ.homNeg a + ψ.homNeg a := by rfl

/-- Orthogonal additivity of `k0Map`: $K_0(\varphi + \psi) = K_0(\varphi) + K_0(\psi)$ for
orthogonal quasi-homomorphisms. -/
theorem k0Map_orthogonalAdd (φ ψ : QuasiHomomorphism A j)
    (horthPos : ∀ x y : A, φ.homPos x * ψ.homPos y = 0)
    (horthNeg : ∀ x y : A, φ.homNeg x * ψ.homNeg y = 0) :
    (φ.orthogonalAdd ψ horthPos horthNeg).k0Map = φ.k0Map + ψ.k0Map := by
  let sigmaQ : QuasiHomomorphism (A × A) j :=
    { homPos := orthogonalCoprodStarAlgHom horthPos
      homNeg := orthogonalCoprodStarAlgHom horthNeg
      injective_ideal := φ.injective_ideal
      mul_mem_range_left := φ.mul_mem_range_left
      sub_mem_range := fun p ↦ by
        obtain ⟨u, hu⟩ := φ.sub_mem_range p.1
        obtain ⟨v, hv⟩ := ψ.sub_mem_range p.2
        refine ⟨u + v, ?_⟩
        change j (u + v) = (φ.homPos p.1 + ψ.homPos p.2) - (φ.homNeg p.1 + ψ.homNeg p.2)
        rw [map_add, hu, hv]
        abel }
  have hsum : φ.orthogonalAdd ψ horthPos horthNeg = sigmaQ.compRight (prodDiagStarAlgHom A) := by
    ext a <;> rfl
  have hl : φ = sigmaQ.compRight (prodInlStarAlgHom A A) := by
    ext a <;> simp [sigmaQ, orthogonalCoprodStarAlgHom]
  have hr : ψ = sigmaQ.compRight (prodInrStarAlgHom A A) := by
    ext a <;> simp [sigmaQ, orthogonalCoprodStarAlgHom]
  have hdiag : prodDiagStarAlgHom A =
      orthogonalSumStarAlgHom (α := prodInlStarAlgHom A A) (β := prodInrStarAlgHom A A)
        (fun _ _ ↦ Prod.ext (mul_zero _) (zero_mul _)) := by
    ext a <;> simp
  rw [congrArg k0Map hsum, k0Map_compRight, hdiag, nonUnitalK0_map_orthogonalSum,
    AddMonoidHom.comp_add, ← k0Map_compRight, ← congrArg k0Map hl,
    ← k0Map_compRight, ← congrArg k0Map hr]

/-- Orthogonal additivity of `k1Map`: $K_1(\varphi + \psi) = K_1(\varphi) + K_1(\psi)$ for
orthogonal quasi-homomorphisms. -/
theorem k1Map_orthogonalAdd (φ ψ : QuasiHomomorphism A j)
    (horthPos : ∀ x y : A, φ.homPos x * ψ.homPos y = 0)
    (horthNeg : ∀ x y : A, φ.homNeg x * ψ.homNeg y = 0) :
    (φ.orthogonalAdd ψ horthPos horthNeg).k1Map = φ.k1Map + ψ.k1Map := by
  let sigmaQ : QuasiHomomorphism (A × A) j :=
    { homPos := orthogonalCoprodStarAlgHom horthPos
      homNeg := orthogonalCoprodStarAlgHom horthNeg
      injective_ideal := φ.injective_ideal
      mul_mem_range_left := φ.mul_mem_range_left
      sub_mem_range := fun p ↦ by
        obtain ⟨u, hu⟩ := φ.sub_mem_range p.1
        obtain ⟨v, hv⟩ := ψ.sub_mem_range p.2
        refine ⟨u + v, ?_⟩
        change j (u + v) = (φ.homPos p.1 + ψ.homPos p.2) - (φ.homNeg p.1 + ψ.homNeg p.2)
        rw [map_add, hu, hv]
        abel }
  have hsum : φ.orthogonalAdd ψ horthPos horthNeg = sigmaQ.compRight (prodDiagStarAlgHom A) := by
    ext a <;> rfl
  have hl : φ = sigmaQ.compRight (prodInlStarAlgHom A A) := by
    ext a <;> simp [sigmaQ, orthogonalCoprodStarAlgHom]
  have hr : ψ = sigmaQ.compRight (prodInrStarAlgHom A A) := by
    ext a <;> simp [sigmaQ, orthogonalCoprodStarAlgHom]
  have hdiag : prodDiagStarAlgHom A =
      orthogonalSumStarAlgHom (α := prodInlStarAlgHom A A) (β := prodInrStarAlgHom A A)
        (fun _ _ ↦ Prod.ext (mul_zero _) (zero_mul _)) := by
    ext a <;> simp
  rw [congrArg k1Map hsum, k1Map_compRight, hdiag, nonUnitalK1_map_orthogonalSum,
    AddMonoidHom.comp_add, ← k1Map_compRight, ← congrArg k1Map hl,
    ← k1Map_compRight, ← congrArg k1Map hr]

/-- Non-triviality benchmark: there exists a quasi-homomorphism $\varphi : \mathbb{C} \to
(\mathbb{C} \times \mathbb{C}) \trianglerighteq \mathbb{C}$ over the proper ideal
$j(z) = (z, 0)$ such that neither $\varphi_+$ nor $\varphi_-$ maps into $\mathrm{range}\,j$, yet
$K_0(\varphi) : K_0(\mathbb{C}) \to K_0(\mathbb{C})$ is the identity (hence non-zero). -/
theorem exists_proper_ideal_nontrivial_k0Map :
    ∃ φ : QuasiHomomorphism ℂ (prodInlStarAlgHom ℂ ℂ),
      (∃ z : ℂ, φ.homPos z ∉ Set.range (prodInlStarAlgHom ℂ ℂ)) ∧
      (∃ z : ℂ, φ.homNeg z ∉ Set.range (prodInlStarAlgHom ℂ ℂ)) ∧
      φ.k0Map = AddMonoidHom.id (NonUnitalK0 ℂ) ∧
      φ.k0Map ≠ 0 := by
  let φ : QuasiHomomorphism ℂ (prodInlStarAlgHom ℂ ℂ) :=
    { homPos := prodDiagStarAlgHom ℂ
      homNeg := prodInrStarAlgHom ℂ ℂ
      injective_ideal := prodInl_injective
      mul_mem_range_left := fun x y ↦ ⟨x.1 * y, Prod.ext rfl (mul_zero x.2).symm⟩
      sub_mem_range := fun z ↦ ⟨z, Prod.ext (sub_zero z).symm (sub_self z).symm⟩ }
  have hid : φ.k0Map = AddMonoidHom.id (NonUnitalK0 ℂ) := by
    let idHom : ℂ →⋆ₙₐ[ℂ] ℂ := NonUnitalStarAlgHom.id ℂ ℂ
    have hpost := φ.k0Map_compLeft (j' := idHom) idHom (prodFstStarAlgHom ℂ ℂ)
      (fun _ ↦ rfl) Function.injective_id (fun x y ↦ ⟨x * y, rfl⟩)
    have hid_map : NonUnitalK0.map idHom = AddMonoidHom.id (NonUnitalK0 ℂ) :=
      NonUnitalK0.map_id
    rw [hid_map, AddMonoidHom.id_comp] at hpost
    have heq : φ.compLeft (j' := idHom) idHom (prodFstStarAlgHom ℂ ℂ)
        (fun _ ↦ rfl) Function.injective_id (fun x y ↦ ⟨x * y, rfl⟩) =
        ofHom idHom := by
      ext z <;> rfl
    rw [← hpost, congrArg k0Map heq, k0Map_ofHom, hid_map]
  refine ⟨φ, ⟨1, ?_⟩, ⟨1, ?_⟩, hid, ?_⟩
  · rintro ⟨w, hw⟩
    have h2 : (0 : ℂ) = 1 := congrArg Prod.snd hw
    exact zero_ne_one h2
  · rintro ⟨w, hw⟩
    have h2 : (0 : ℂ) = 1 := congrArg Prod.snd hw
    exact zero_ne_one h2
  · intro hzero
    have hnt : Nontrivial (NonUnitalK0 ℂ) := nontrivial_nonUnitalK0_complex
    obtain ⟨x, hx⟩ := @exists_ne (NonUnitalK0 ℂ) hnt 0
    exact hx (by simpa [hid] using DFunLike.congr_fun hzero x)

end FunctorialityAndHomotopy

end QuasiHomomorphism

end CStarAlgebra
