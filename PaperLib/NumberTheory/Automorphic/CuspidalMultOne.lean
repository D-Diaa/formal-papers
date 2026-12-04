module
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Global Whittaker Uniqueness and Cuspidal Multiplicity One for General Linear Groups
Formalization of Shalika's global Multiplicity One theorem for cuspidal representations of general
linear groups over number fields, restricted tensor Euler factorization, strict cuspidal subspace
equality, isotypic projectors, unitary spectral orthogonality, Satake rigidity, and sharpness.
## References
* J. A. Shalika (1974), *The multiplicity one theorem for GL_n*, Ann. of Math. (2) **100**,
  171-193, Theorem 1.1 and Theorem 5.5.
* H. Jacquet and J. A. Shalika (1981), *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. **103**, 499-558 and 777-815.
* D. Bump (1997), *Automorphic Forms and Representations*, Vol. **55**, Section 3.5 and
  Theorem 3.5.4.
-/
@[expose] public section
namespace NumberTheory.Automorphic.CuspidalMultOne
/-! ### 1. Adelic Principal Subgroup, Upper Unipotent Radical, and Frobenius Reciprocity -/
section AdelicUnipotent
/-- Diagonal principal group homomorphism embedding `GL_n(E)` into `GL_n(𝔸_E)`. -/
noncomputable def adelicPrincipalHom (E : Type*) [Field E] [NumberField E] (n : ℕ) : GL (Fin n) E →*
    GL (Fin n) (NumberField.AdeleRing (NumberField.RingOfIntegers E) E) :=
  Matrix.GeneralLinearGroup.map (algebraMap E (NumberField.AdeleRing (NumberField.RingOfIntegers E)
  E))
/-- Matrix entry evaluation of `adelicPrincipalHom`. -/
@[scoped simp]
theorem adelicPrincipalHom_val_apply (E : Type*) [Field E] [NumberField E] (n : ℕ) (γ : GL (Fin n)
  E) (i j : Fin n) : (adelicPrincipalHom E n γ).val i j = algebraMap E (NumberField.AdeleRing
  (NumberField.RingOfIntegers E) E) (γ.val i j) := rfl
/-- The diagonal principal homomorphism `GL_n(E) →* GL_n(𝔸_E)` is injective for every `n`. -/
theorem adelicPrincipalHom_injective (E : Type*) [Field E] [NumberField E] (n : ℕ) :
  Function.Injective (adelicPrincipalHom E n) := fun _ _ hγ ↦ Units.ext (Matrix.ext fun i j ↦
  NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers E) E (congrArg (fun g : GL
  (Fin n) _ ↦ g.val i j) hγ))
/-- Principal rational subgroup `GL_n(E)` inside the adelic group `GL_n(𝔸_E)`. -/
noncomputable def adelicPrincipalSubgroup (E : Type*) [Field E] [NumberField E] (n : ℕ) : Subgroup
  (GL (Fin n) (NumberField.AdeleRing (NumberField.RingOfIntegers E) E)) := (adelicPrincipalHom E
  n).range
/-- Membership characterization for `adelicPrincipalSubgroup`. -/
theorem mem_adelicPrincipalSubgroup_iff {E : Type*} [Field E] [NumberField E] {n : ℕ} {g : GL (Fin
  n) (NumberField.AdeleRing (NumberField.RingOfIntegers E) E)} : g ∈ adelicPrincipalSubgroup E n ↔ ∃
  γ : GL (Fin n) E, adelicPrincipalHom E n γ = g := Iff.rfl
/-- For `1 ≤ n`, the principal scalar-center embedding `Eˣ →* GL_n(𝔸_E)` is injective. -/
theorem adelicScalarCenter_injective (E : Type*) [Field E] [NumberField E] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective ((adelicPrincipalHom E n).comp (Matrix.GeneralLinearGroup.scalar (Fin n))) :=
  fun _ _ hab ↦ Units.ext (by
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using congrArg (fun g : GL
      (Fin n) E ↦ g.val ⟨0, hn⟩ ⟨0, hn⟩) (adelicPrincipalHom_injective E n hab))
private theorem upperTri_mul_zero {R : Type*} [CommRing R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, j < i → A i j = 0) (hB : ∀ i j : Fin n, j < i → B i j = 0) (i j : Fin n)
    (hij : j < i) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : k < i
  · rw [hA i k hik, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij (not_lt.mp hik)), mul_zero]
private theorem upperUnitri_mul_diag {R : Type*} [CommRing R] {n : ℕ} {A B : Matrix (Fin n) (Fin n)
    R} (hAd : ∀ i : Fin n, A i i = 1) (hAl : ∀ i j : Fin n, j < i → A i j = 0) (hBd : ∀ i : Fin n, B
    i i = 1) (hBl : ∀ i j : Fin n, j < i → B i j = 0) (i : Fin n) : (A * B) i i = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hAd i, hBd i, mul_one]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hAl i k hlt, zero_mul]
    · rw [hBl k i hgt, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Maximal upper unitriangular subgroup `N_n(R) ≤ GL_n(R)` over a commutative ring `R`. -/
def upperUnipotentSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) :=
  { carrier := {u | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, j < i → u.val i j = 0) ∧
      (∀ i : Fin n, (u⁻¹).val i i = 1) ∧ (∀ i j : Fin n, j < i → (u⁻¹).val i j = 0)}
    mul_mem' := fun {a b} ha hb ↦ by
      exact ⟨upperUnitri_mul_diag ha.1 ha.2.1 hb.1 hb.2.1, upperTri_mul_zero ha.2.1 hb.2.1,
        fun i ↦ mul_inv_rev a b ▸ upperUnitri_mul_diag hb.2.2.1 hb.2.2.2 ha.2.2.1 ha.2.2.2 i,
        fun i j hij ↦ mul_inv_rev a b ▸ upperTri_mul_zero hb.2.2.2 ha.2.2.2 i j hij⟩
    one_mem' := by
      exact ⟨Matrix.one_apply_eq, fun _ _ hij ↦ Matrix.one_apply_ne (ne_of_gt hij),
        fun i ↦ inv_one (G := GL (Fin n) R) ▸ Matrix.one_apply_eq i,
        fun _ _ hij ↦ inv_one (G := GL (Fin n) R) ▸ Matrix.one_apply_ne (ne_of_gt hij)⟩
    inv_mem' := fun ha ↦ ⟨ha.2.2.1, ha.2.2.2, by simpa using ha.1, by simpa using ha.2.1⟩ }
/-- Membership characterization for `upperUnipotentSubgroup R n`. -/
theorem mem_upperUnipotentSubgroup_iff {R : Type*} [CommRing R] {n : ℕ} {u : GL (Fin n) R} : u ∈
  upperUnipotentSubgroup R n ↔ (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, j < i → u.val i j = 0)
  ∧ (∀ i : Fin n, (u⁻¹).val i i = 1) ∧ (∀ i j : Fin n, j < i → (u⁻¹).val i j = 0) := Iff.rfl
/-- Every upper unitriangular matrix in `N_n(R)` has determinant `1`. -/
theorem det_eq_one_of_mem_upperUnipotent {R : Type*} [CommRing R] {n : ℕ} {u : GL (Fin n) R} (hu : u
    ∈ upperUnipotentSubgroup R n) : Matrix.det u.val = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hu.2.1 i j hij)]
  exact Finset.prod_eq_one fun i _ ↦ hu.1 i
/-- Sum of the first superdiagonal entries `∑_{i + 1 < n} M_{i, i + 1}` of an `n × n` matrix. -/
def superdiagSum {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R := ∑ i : Fin n,
  if h : i.1 + 1 < n then M i ⟨i.1 + 1, h⟩ else 0
/-- The superdiagonal sum of the identity matrix vanishes. -/
theorem superdiagSum_one (R : Type*) [CommRing R] (n : ℕ) : superdiagSum (1 : Matrix (Fin n) (Fin n)
  R) = 0 := Finset.sum_eq_zero fun i _ ↦ by
  split_ifs with h
  · exact Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.1)))
  · rfl
/-- On `upperUnipotentSubgroup R n`, `superdiagSum` turns matrix multiplication into addition. -/
theorem superdiagSum_mul_of_mem_upperUnipotent {R : Type*} [CommRing R] {n : ℕ} {u₁ u₂ : GL (Fin n)
    R} (hu₁ : u₁ ∈ upperUnipotentSubgroup R n) (hu₂ : u₂ ∈ upperUnipotentSubgroup R n) :
    superdiagSum (u₁.val * u₂.val) = superdiagSum u₁.val + superdiagSum u₂.val := by
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · let j : Fin n := ⟨i.1 + 1, h⟩
    have hij : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.1))
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
    · rw [Finset.sum_pair hij, hu₁.1 i, one_mul, hu₂.1 j, mul_one, add_comm]
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hik : k < i
      · rw [hu₁.2.1 i k hik, zero_mul]
      · have hjk : j < k := by
          have hle : i.1 ≤ k.1 := not_lt.mp hik
          have hne1 : i.1 ≠ k.1 := fun hv ↦ hk.1 (Fin.ext hv.symm)
          have hne2 : i.1 + 1 ≠ k.1 := fun hv ↦ hk.2 (Fin.ext hv.symm)
          change i.1 + 1 < k.1
          omega
        rw [hu₂.2.1 k j hjk, mul_zero]
  · simp
/-- Multiplicative character `N_n(R) →* Kˣ` attached to `ψ : AddChar R Kˣ` via `superdiagSum`. -/
def unipotentAddCharHom {R K : Type*} [CommRing R] [CommRing K] (n : ℕ) (ψ : AddChar R Kˣ) :
    upperUnipotentSubgroup R n →* Kˣ where
  toFun u := ψ (superdiagSum u.1.val)
  map_one' := by
    change ψ (superdiagSum (1 : Matrix (Fin n) (Fin n) R)) = 1
    rw [superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u₁ u₂ := by
    change ψ (superdiagSum (u₁.1.val * u₂.1.val)) = _
    rw [superdiagSum_mul_of_mem_upperUnipotent u₁.2 u₂.2, AddChar.map_add_eq_mul]
/-- Evaluation of `unipotentAddCharHom` on an upper unitriangular element. -/
theorem unipotentAddCharHom_apply {R K : Type*} [CommRing R] [CommRing K] (n : ℕ) (ψ : AddChar R Kˣ)
  (u : upperUnipotentSubgroup R n) : unipotentAddCharHom n ψ u = ψ (superdiagSum u.1.val) := rfl
end AdelicUnipotent
/-- Space of left `(U, χ)`-covariant Whittaker functions `W : G → K` (`W(u g) = χ(u) W(g)`). -/
def whittakerFuncSubmodule (K : Type*) [CommRing K] {G : Type*} [Group G] (U : Subgroup G) (χ : U →*
    Kˣ) : Submodule K (G → K) :=
  { carrier := {W | ∀ (u : U) (g : G), W (u.1 * g) = (χ u : K) * W g}
    add_mem' := fun h₁ h₂ u g ↦ by simp only [Pi.add_apply, h₁ u g, h₂ u g, mul_add]
    zero_mem' := fun _ _ ↦ by simp
    smul_mem' := fun c {W} hW u g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hW u g]
      ring }
/-- Right-translation `G`-representation on `whittakerFuncSubmodule K U χ`. -/
def whittakerRightRep (K : Type*) [CommRing K] {G : Type*} [Group G] (U : Subgroup G) (χ : U →* Kˣ)
    : Representation K G (whittakerFuncSubmodule K U χ) where
  toFun g :=
    { toFun := fun W ↦ ⟨fun x ↦ W.1 (x * g), fun u x ↦ by
        dsimp only
        rw [mul_assoc]
        exact W.2 u (x * g)⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun W ↦ Subtype.ext (funext fun x ↦ congrArg W.1 (mul_one x))
  map_mul' g₁ g₂ := LinearMap.ext fun W ↦ Subtype.ext (funext fun x ↦
    congrArg W.1 (mul_assoc x g₁ g₂).symm)
/-- Evaluation `W ↦ W(1)` at the identity element on `whittakerFuncSubmodule K U χ`. -/
def whittakerEvalOne (K : Type*) [CommRing K] {G : Type*} [Group G] (U : Subgroup G) (χ : U →* Kˣ) :
    whittakerFuncSubmodule K U χ →ₗ[K] K :=
  { toFun := fun W ↦ W.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
section LocalWhittaker
variable {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V]
/-- Predicate asserting that `Λ : V →ₗ[K] K` on `ρ` transforms by `χ : U →* Kˣ` under `U ≤ G`. -/
def IsWhittakerFunctional (U : Subgroup G) (χ : U →* Kˣ) (ρ : Representation K G V) (Λ : V →ₗ[K] K)
    : Prop := ∀ (u : U) (v : V), Λ (ρ u.1 v) = (χ u : K) * Λ v
/-- Submodule `Hom_U(ρ|_U, χ)` of `(U, χ)`-Whittaker functionals inside `V →ₗ[K] K`. -/
def whittakerSubmodule (U : Subgroup G) (χ : U →* Kˣ) (ρ : Representation K G V) : Submodule K (V
    →ₗ[K] K) :=
  { carrier := {Λ | IsWhittakerFunctional U χ ρ Λ}
    add_mem' := fun h₁ h₂ u v ↦ by simp only [LinearMap.add_apply, h₁ u v, h₂ u v, mul_add]
    zero_mem' := fun _ _ ↦ by simp
    smul_mem' := fun c {Λ} hΛ u v ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u v]
      ring }
/-- Membership in `whittakerSubmodule` is equivalent to `IsWhittakerFunctional`. -/
@[scoped simp]
theorem mem_whittakerSubmodule_iff {U : Subgroup G} {χ : U →* Kˣ} {ρ : Representation K G V} {Λ : V
  →ₗ[K] K} : Λ ∈ whittakerSubmodule U χ ρ ↔ IsWhittakerFunctional U χ ρ Λ := Iff.rfl
/-- Linear isomorphism of `(U, χ)`-Whittaker spaces induced by a `G`-representation equivalence. -/
def whittakerEquivCongr {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] {U : Subgroup G} {χ : U →* Kˣ}
    {ρ₁ : Representation K G V} {ρ₂ : Representation K G V₂} (φ : ρ₁.Equiv ρ₂) : whittakerSubmodule
    U χ ρ₂ ≃ₗ[K] whittakerSubmodule U χ ρ₁ where
  toFun Λ := ⟨Λ.1.comp φ.toLinearMap, fun u v ↦ by
    change Λ.1 (φ.toIntertwiningMap (ρ₁ u.1 v)) = (χ u : K) * Λ.1 (φ.toIntertwiningMap v)
    rw [Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ φ.toIntertwiningMap u.1 v]
    exact Λ.2 u (φ v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Λ := ⟨Λ.1.comp φ.symm.toLinearMap, fun u w ↦ by
    change Λ.1 (φ.symm.toIntertwiningMap (ρ₂ u.1 w)) = (χ u : K) * Λ.1 (φ.symm.toIntertwiningMap w)
    rw [Representation.IntertwiningMap.isIntertwining ρ₂ ρ₁ φ.symm.toIntertwiningMap u.1 w]
    exact Λ.2 u (φ.symm w)⟩
  left_inv Λ := Subtype.ext (LinearMap.ext fun w ↦ congrArg Λ.1 (φ.apply_symm_apply w))
  right_inv Λ := Subtype.ext (LinearMap.ext fun v ↦ congrArg Λ.1 (φ.symm_apply_apply v))
/-- Pointwise evaluation of `whittakerEquivCongr`. -/
theorem whittakerEquivCongr_apply {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] {U : Subgroup G} {χ :
  U →* Kˣ} {ρ₁ : Representation K G V} {ρ₂ : Representation K G V₂} (φ : ρ₁.Equiv ρ₂) (Λ :
  whittakerSubmodule U χ ρ₂) (v : V) : (whittakerEquivCongr (U := U) (χ := χ) φ Λ).1 v = Λ.1 (φ v)
  := rfl
/-- Frobenius reciprocity isomorphism `Hom_U(ρ|_U, χ) ≃ₗ[K] Hom_G(ρ, Ind_U^G χ)`. -/
def frobeniusWhittakerEquiv (U : Subgroup G) (χ : U →* Kˣ) (ρ : Representation K G V) :
    whittakerSubmodule U χ ρ ≃ₗ[K] ρ.IntertwiningMap (whittakerRightRep K U χ) where
  toFun Λ :=
    { toFun := fun v ↦ ⟨fun g ↦ Λ.1 (ρ g v), fun u g ↦ by
        dsimp only
        rw [map_mul, mul_apply_eq_comp, Λ.2 u (ρ g v)]⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (funext fun g ↦
        (congrArg Λ.1 (map_add (ρ g) v₁ v₂)).trans (map_add Λ.1 _ _))
      map_smul' := fun c v ↦ Subtype.ext (funext fun g ↦ by
        change Λ.1 (ρ g (c • v)) = c * Λ.1 (ρ g v)
        rw [map_smul, map_smul, smul_eq_mul])
      isIntertwining' := fun h ↦ LinearMap.ext fun v ↦ Subtype.ext (funext fun g ↦ by
        change Λ.1 (ρ g (ρ h v)) = Λ.1 (ρ (g * h) v)
        rw [map_mul, mul_apply_eq_comp]) }
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  invFun T := ⟨(whittakerEvalOne K U χ).comp T.toLinearMap, fun u v ↦ by
    change (T (ρ u.1 v)).1 1 = (χ u : K) * (T v).1 1
    rw [Representation.IntertwiningMap.isIntertwining ρ (whittakerRightRep K U χ) T u.1 v]
    change (T v).1 (1 * u.1) = (χ u : K) * (T v).1 1
    rw [one_mul, ← mul_one u.1]
    exact (T v).2 u 1⟩
  left_inv Λ := Subtype.ext (LinearMap.ext fun v ↦ by
    change Λ.1 (ρ 1 v) = Λ.1 v
    rw [map_one, one_apply_eq_self])
  right_inv T := Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext (funext fun g
    ↦ by
      change (T (ρ g v)).1 1 = (T v).1 g
      rw [Representation.IntertwiningMap.isIntertwining ρ (whittakerRightRep K U χ) T g v]
      exact congrArg (T v).1 (one_mul g)))
/-- Local Whittaker multiplicity-at-most-one property on `ρ`. -/
def HasLocalWhittakerMultOne (U : Subgroup G) (χ : U →* Kˣ) (ρ : Representation K G V) : Prop := ∀
  Λ₁ ∈ whittakerSubmodule U χ ρ, ∀ Λ₂ ∈ whittakerSubmodule U χ ρ, Λ₁ ≠ 0 → ∃ c : K, Λ₂ = c • Λ₁
end LocalWhittaker
private theorem rank_le_one_of_smul_all {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (h : ∀ x y : M, x ≠ 0 → ∃ c : K, y = c • x) : Module.rank K M ≤ 1 := by
  by_cases htriv : ∀ x : M, x = 0
  · have hsub : Subsingleton M := ⟨fun x y ↦ (htriv x).trans (htriv y).symm⟩
    rw [rank_subsingleton']
    exact zero_le_one
  · rcases not_forall.mp htriv with ⟨x₀, hx₀⟩
    have hle := Submodule.rank_mono (s := (⊤ : Submodule K M)) (t := Submodule.span K {x₀})
      fun y _ ↦
        let ⟨c, hc⟩ := h x₀ y hx₀
        Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    rw [rank_top] at hle
    exact hle.trans ((rank_span_le ({x₀} : Set M)).trans (by simp))
section LocalWhittakerField
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
/-- Nonzero Whittaker functionals on irreducible representations induce injective realizations. -/
theorem frobeniusWhittaker_injective_of_isIrreducible {U : Subgroup G} {χ : U →* Kˣ} {ρ :
    Representation K G V} (Λ : whittakerSubmodule U χ ρ) [Representation.IsIrreducible ρ] (hΛ : Λ ≠
    0) : Function.Injective (frobeniusWhittakerEquiv U χ ρ Λ) :=
  (Representation.IsIrreducible.injective_or_eq_zero (frobeniusWhittakerEquiv U χ ρ
  Λ)).resolve_right fun hzero ↦ hΛ ((frobeniusWhittakerEquiv U χ ρ).injective (hzero.trans (map_zero
  _).symm))
/-- Transfer of `HasLocalWhittakerMultOne` across an isomorphism of `G`-representations. -/
theorem hasLocalWhittakerMultOne_of_equiv {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] {U : Subgroup
  G} {χ : U →* Kˣ} {ρ₁ : Representation K G V} {ρ₂ : Representation K G V₂} (φ : ρ₁.Equiv ρ₂) (h₁ :
  HasLocalWhittakerMultOne U χ ρ₁) : HasLocalWhittakerMultOne U χ ρ₂ := fun Λ₁ hΛ₁ Λ₂ hΛ₂ hne ↦ by
  let e := whittakerEquivCongr (U := U) (χ := χ) φ
  have h1ne : (e ⟨Λ₁, hΛ₁⟩).1 ≠ 0 := fun hz ↦ hne (congrArg Subtype.val (e.injective ((Subtype.ext
    hz).trans (map_zero e).symm)))
  rcases h₁ _ (e ⟨Λ₁, hΛ₁⟩).2 _ (e ⟨Λ₂, hΛ₂⟩).2 h1ne with ⟨c, hc⟩
  exact ⟨c, congrArg Subtype.val (e.injective ((Subtype.ext hc).trans (map_smul e _ _).symm))⟩
/-- Uniqueness of spherically normalized Whittaker functionals (`Λ₁(v₀) = 1 = Λ₂(v₀)`). -/
theorem eq_of_hasLocalWhittakerMultOne_of_apply_eq_one {U : Subgroup G} {χ : U →* Kˣ} {ρ :
    Representation K G V} (hmult : HasLocalWhittakerMultOne U χ ρ) {Λ₁ Λ₂ : V →ₗ[K] K} (h₁ : Λ₁ ∈
    whittakerSubmodule U χ ρ) (h₂ : Λ₂ ∈ whittakerSubmodule U χ ρ) {v₀ : V} (hv₁ : Λ₁ v₀ = 1) (hv₂ :
    Λ₂ v₀ = 1) : Λ₁ = Λ₂ := by
  have hne : Λ₁ ≠ 0 := fun hz ↦ zero_ne_one (by rw [← hv₁, hz, LinearMap.zero_apply])
  rcases hmult Λ₁ h₁ Λ₂ h₂ hne with ⟨c, hc⟩
  have hev : Λ₂ v₀ = (c • Λ₁) v₀ := congrArg (fun f : V →ₗ[K] K ↦ f v₀) hc
  rw [hv₂, LinearMap.smul_apply, smul_eq_mul, hv₁, mul_one] at hev
  rw [hc, ← hev, one_smul]
/-- Under `HasLocalWhittakerMultOne`, the cardinal dimension of `whittakerSubmodule` is `≤ 1`. -/
theorem whittaker_rank_le_one {U : Subgroup G} {χ : U →* Kˣ} {ρ : Representation K G V} (hmult :
    HasLocalWhittakerMultOne U χ ρ) : Module.rank K (whittakerSubmodule U χ ρ) ≤ 1 :=
  rank_le_one_of_smul_all (K := K) (M := whittakerSubmodule U χ ρ) fun x y hx ↦
    let ⟨c, hc⟩ := hmult x.1 x.2 y.1 y.2 (fun h : x.1 = 0 ↦ hx (Subtype.ext h))
    ⟨c, Subtype.ext hc⟩
end LocalWhittakerField
/-! ### 2. Restricted Tensor Product Euler Factorization of Global Whittaker Functionals -/
section RestrictedEuler
/-- Pure-data restricted tensor product Whittaker family across an arbitrary place index `ι`. -/
structure RestrictedWhittakerFactor (K ι : Type*) (G : ι → Type*) (V : ι → Type*) [Field K] [∀ i,
    Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] where
  /-- Finite set `S` of ramified places outside which local vectors are spherical. -/
  ramifiedPlaces : Finset ι
  /-- Local maximal unipotent subgroup `N_i ≤ G_i` at each place `i`. -/
  unipotentSubgroup : ∀ i : ι, Subgroup (G i)
  /-- Local unipotent character `ψ_i : N_i →* Kˣ` at each place `i`. -/
  localChar : ∀ i : ι, unipotentSubgroup i →* Kˣ
  /-- Local representation `π_i` of `G_i` on `V_i` at each place `i`. -/
  localRep : ∀ i : ι, Representation K (G i) (V i)
  /-- Distinguished unramified spherical vector `v_i° ∈ V_i` at each place `i`. -/
  sphericalVec : ∀ i : ι, V i
  /-- Normalized local functional `Λ_i° : V_i →ₗ[K] K` at each place `i`. -/
  normalizedFunctional : ∀ i : ι, V i →ₗ[K] K
variable {K ι : Type*} {G V : ι → Type*} [Field K] [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀
  i, Module K (V i)]
/-- Restricted pure tensor predicate: `ξ` agrees with `F.sphericalVec` outside a finite `T ⊇ S`. -/
def IsRestrictedPureTensor (F : RestrictedWhittakerFactor K ι G V) (ξ : ∀ i : ι, V i) : Prop := ∃ T
  : Finset ι, F.ramifiedPlaces ⊆ T ∧ ∀ i : ι, i ∉ T → ξ i = F.sphericalVec i
/-- The base spherical family `F.sphericalVec` is always a restricted pure tensor. -/
theorem isRestrictedPureTensor_spherical (F : RestrictedWhittakerFactor K ι G V) :
  IsRestrictedPureTensor F F.sphericalVec := ⟨F.ramifiedPlaces, Finset.Subset.refl _, fun _ _ ↦
    rfl⟩
/-- Finite Euler product `∏_{i ∈ T} Λ_i°(ξ_i)` of normalized local functionals over `T`. -/
def eulerWhittakerEval (F : RestrictedWhittakerFactor K ι G V) (T : Finset ι) (ξ : ∀ i : ι, V i) : K
  := ∏ i ∈ T, F.normalizedFunctional i (ξ i)
/-- Admissibility of a restricted Whittaker factor across local places and ramified set `S`. -/
def IsEulerWhittakerAdmissible (F : RestrictedWhittakerFactor K ι G V) : Prop := (∀ i : ι,
  F.normalizedFunctional i ∈ whittakerSubmodule (F.unipotentSubgroup i) (F.localChar i) (F.localRep
  i)) ∧ (∀ i : ι, i ∉ F.ramifiedPlaces → F.normalizedFunctional i (F.sphericalVec i) = 1) ∧ (∀ i ∈
  F.ramifiedPlaces, F.normalizedFunctional i (F.sphericalVec i) ≠ 0) ∧ (∀ i : ι,
  HasLocalWhittakerMultOne (F.unipotentSubgroup i) (F.localChar i) (F.localRep i))
/-- Under `IsEulerWhittakerAdmissible`, every place satisfies `Λ_i°(v_i°) ≠ 0`. -/
theorem normalizedFunctional_spherical_ne_zero {F : RestrictedWhittakerFactor K ι G V} (hF :
    IsEulerWhittakerAdmissible F) (i : ι) : F.normalizedFunctional i (F.sphericalVec i) ≠ 0 := by
  by_cases hi : i ∈ F.ramifiedPlaces
  · exact hF.2.2.1 i hi
  · rw [hF.2.1 i hi]
    exact one_ne_zero
/-- Nonvanishing of the ramified Euler normalization constant `∏_{i ∈ S} Λ_i°(v_i°) ≠ 0`. -/
theorem eulerWhittakerEval_ramified_ne_zero {F : RestrictedWhittakerFactor K ι G V} (hF :
    IsEulerWhittakerAdmissible F) : eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ hF.2.2.1 i hi
/-- Enlarging `T₁ ⊆ T₂` above `F.ramifiedPlaces` preserves `eulerWhittakerEval` on pure tensors. -/
theorem eulerWhittakerEval_congr_superset {F : RestrictedWhittakerFactor K ι G V} (hF :
  IsEulerWhittakerAdmissible F) {T₁ T₂ : Finset ι} (hS : F.ramifiedPlaces ⊆ T₁) (hT : T₁ ⊆ T₂) {ξ :
  ∀ i : ι, V i} (hξ : ∀ i : ι, i ∉ T₁ → ξ i = F.sphericalVec i) : eulerWhittakerEval F T₂ ξ =
  eulerWhittakerEval F T₁ ξ := (Finset.prod_subset hT fun i _ hi₁ ↦ by rw [hξ i hi₁, hF.2.1 i (fun
  hs ↦ hi₁ (hS hs))]).symm
/-- Factorizable global Whittaker functional on pure tensors. -/
def IsFactorizableWhittaker [DecidableEq ι] (F : RestrictedWhittakerFactor K ι G V) (B : (∀ i : ι, V
  i) → K) : Prop := ∀ (ξ : ∀ i : ι, V i), IsRestrictedPureTensor F ξ → ∀ i : ι, ∃ Λ ∈
  whittakerSubmodule (F.unipotentSubgroup i) (F.localChar i) (F.localRep i), ∀ w : V i, B
  (Function.update ξ i w) = Λ w
private theorem factorizableWhittaker_update_step [DecidableEq ι] {F : RestrictedWhittakerFactor K ι
    G V} (hF : IsEulerWhittakerAdmissible F) {B : (∀ i : ι, V i) → K} (hB : IsFactorizableWhittaker
    F B) {η : ∀ i : ι, V i} (hη : IsRestrictedPureTensor F η) (j : ι) (hj : η j = F.sphericalVec j)
    (w : V j) : B (Function.update η j w) = B η * (F.normalizedFunctional j (F.sphericalVec j))⁻¹ *
    F.normalizedFunctional j w := by
  rcases hB η hη j with ⟨Λ, hΛ, heval⟩
  have hnorm_ne0 := normalizedFunctional_spherical_ne_zero hF j
  rcases hF.2.2.2 j (F.normalizedFunctional j) (hF.1 j) Λ hΛ (fun hz ↦ hnorm_ne0 (by rw [hz,
    LinearMap.zero_apply])) with ⟨c, hc⟩
  have hbase : B η = c * F.normalizedFunctional j (F.sphericalVec j) := by
    have h1 := heval (F.sphericalVec j)
    rwa [Function.update_eq_self_iff.mpr hj.symm, hc, LinearMap.smul_apply, smul_eq_mul] at h1
  rw [heval w, hc, LinearMap.smul_apply, smul_eq_mul, hbase, mul_inv_cancel_right₀ hnorm_ne0]
/-- **Shalika-Bump Restricted Tensor Product Euler Factorization**: `B` factors over `T ⊇ S`. -/
theorem factorizableWhittaker_eq_smul_euler [DecidableEq ι] {F : RestrictedWhittakerFactor K ι G V}
    (hF : IsEulerWhittakerAdmissible F) {B : (∀ i : ι, V i) → K} (hB : IsFactorizableWhittaker F B)
    {T : Finset ι} (hS : F.ramifiedPlaces ⊆ T) {ξ : ∀ i : ι, V i} (hξ : ∀ i : ι, i ∉ T → ξ i =
    F.sphericalVec i) : B ξ = B F.sphericalVec * (eulerWhittakerEval F F.ramifiedPlaces
    F.sphericalVec)⁻¹ * eulerWhittakerEval F T ξ := by
  have hgen : ∀ D : Finset ι, D ⊆ T → ∀ ζ : ∀ i : ι, V i, (∀ i : ι, i ∉ D → ζ i = F.sphericalVec i)
    → B ζ = B F.sphericalVec * (eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec)⁻¹ *
    eulerWhittakerEval F T ζ := fun D ↦ Finset.induction_on D (fun _ ζ hζ ↦ by
      rw [funext fun i ↦ hζ i (Finset.notMem_empty i), eulerWhittakerEval_congr_superset hF
        (Finset.Subset.refl _) hS (fun _ _ ↦ rfl), inv_mul_cancel_right₀
        (eulerWhittakerEval_ramified_ne_zero hF)])
    (fun j D' _ ih hDT ζ hζ ↦ by
      let η : ∀ i : ι, V i := Function.update ζ j (F.sphericalVec j)
      have hD'T : D' ⊆ T := (Finset.subset_insert j D').trans hDT
      have hηD' : ∀ i : ι, i ∉ D' → η i = F.sphericalVec i := fun i hi ↦ by
        by_cases hij : i = j
        · subst hij
          simp [η]
        · exact (Function.update_of_ne hij _ _).trans (hζ i (fun hm ↦ (Finset.mem_insert.mp hm).elim
            hij hi))
      have hstep := factorizableWhittaker_update_step hF hB ⟨T, hS, fun i hi ↦ hηD' i (fun hd ↦ hi
        (hD'T hd))⟩ j (by simp [η]) (ζ j)
      have hupd : Function.update η j (ζ j) = ζ := funext fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp [η]
        · simp [η, hij]
      rw [hupd, ih hD'T η hηD'] at hstep
      have hjT : j ∈ T := hDT (Finset.mem_insert_self j D')
      have hηj : η j = F.sphericalVec j := by simp [η]
      have hprod_η : eulerWhittakerEval F T η = F.normalizedFunctional j (F.sphericalVec j) * ∏ i ∈
        T.erase j, F.normalizedFunctional i (ζ i) := by
        unfold eulerWhittakerEval
        rw [← Finset.mul_prod_erase T _ hjT, hηj]
        congr 1
        exact Finset.prod_congr rfl fun i hi ↦ by simp [η, Finset.ne_of_mem_erase hi]
      have hprod_ζ : eulerWhittakerEval F T ζ = F.normalizedFunctional j (ζ j) * ∏ i ∈ T.erase j,
        F.normalizedFunctional i (ζ i) := (Finset.mul_prod_erase T _ hjT).symm
      rw [hstep, hprod_η, hprod_ζ]
      have hcan := mul_inv_cancel₀ (normalizedFunctional_spherical_ne_zero hF j)
      calc
        B F.sphericalVec * (eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec)⁻¹ *
            (F.normalizedFunctional j (F.sphericalVec j) * ∏ i ∈ T.erase j,
              F.normalizedFunctional i (ζ i)) * (F.normalizedFunctional j (F.sphericalVec j))⁻¹ *
            F.normalizedFunctional j (ζ j)
          = B F.sphericalVec * (eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec)⁻¹ *
              (F.normalizedFunctional j (F.sphericalVec j) * (F.normalizedFunctional j
                (F.sphericalVec j))⁻¹) * (F.normalizedFunctional j (ζ j) * ∏ i ∈ T.erase j,
                F.normalizedFunctional i (ζ i)) := by ring
        _ = _ := by rw [hcan, mul_one])
  exact hgen T (Finset.Subset.refl T) ξ hξ
/-- **Global Restricted Tensor Product Whittaker Uniqueness** (`B₂ = c • B₁` when `B₁(v°) ≠ 0`). -/
theorem factorizableWhittaker_proportional [DecidableEq ι] {F : RestrictedWhittakerFactor K ι G V}
    (hF : IsEulerWhittakerAdmissible F) {B₁ B₂ : (∀ i : ι, V i) → K} (hB₁ : IsFactorizableWhittaker
    F B₁) (hB₂ : IsFactorizableWhittaker F B₂) (hne : B₁ F.sphericalVec ≠ 0) : ∃ c : K, (B₂
    F.sphericalVec ≠ 0 → c ≠ 0) ∧ ∀ ξ : ∀ i : ι, V i, IsRestrictedPureTensor F ξ → B₂ ξ = c * B₁ ξ
    := by
  refine ⟨B₂ F.sphericalVec * (B₁ F.sphericalVec)⁻¹, fun hne₂ ↦ mul_ne_zero hne₂ (inv_ne_zero hne),
    fun ξ ⟨T, hS, hξ⟩ ↦ ?_⟩
  rw [factorizableWhittaker_eq_smul_euler hF hB₁ hS hξ,
    factorizableWhittaker_eq_smul_euler hF hB₂ hS hξ]
  calc
    B₂ F.sphericalVec * (eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec)⁻¹ *
        eulerWhittakerEval F T ξ
      = B₂ F.sphericalVec * ((B₁ F.sphericalVec)⁻¹ * B₁ F.sphericalVec) *
          (eulerWhittakerEval F F.ramifiedPlaces F.sphericalVec)⁻¹ *
          eulerWhittakerEval F T ξ := by rw [inv_mul_cancel₀ hne, mul_one]
    _ = _ := by ring
/-- Two spherically normalized (`B(v°) = 1`) factorizable Whittaker functionals coincide. -/
theorem normalized_factorizableWhittaker_unique [DecidableEq ι] {F : RestrictedWhittakerFactor K ι G
    V} (hF : IsEulerWhittakerAdmissible F) {B₁ B₂ : (∀ i : ι, V i) → K} (hB₁ :
    IsFactorizableWhittaker F B₁) (hB₂ : IsFactorizableWhittaker F B₂) (hn₁ : B₁ F.sphericalVec = 1)
    (hn₂ : B₂ F.sphericalVec = 1) {ξ : ∀ i : ι, V i} (hξ : IsRestrictedPureTensor F ξ) : B₁ ξ = B₂ ξ
    := by
  rcases hξ with ⟨T, hS, hT⟩
  rw [factorizableWhittaker_eq_smul_euler hF hB₁ hS hT, factorizableWhittaker_eq_smul_euler hF hB₂
    hS hT, hn₁, hn₂]
end RestrictedEuler
/-! ### 3. Shalika's Global Multiplicity One, Subspace Equality, and Spectral Orthogonality -/
section CuspidalMultiplicityOne
/-- Pure-data global cuspidal Whittaker embedding on `G`. -/
structure CuspidalWhittakerEmbedding (K G Acusp Wmod : Type*) [CommRing K] [Group G] [AddCommGroup
    Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] where
  /-- Representation of `G` on the cuspidal automorphic module `Acusp`. -/
  cuspRep : Representation K G Acusp
  /-- Representation of `G` on the global Whittaker function module `Wmod`. -/
  whittakerRep : Representation K G Wmod
  /-- Global Whittaker Fourier-unfolding intertwining operator `Acusp →_G Wmod`. -/
  whittakerTransform : cuspRep.IntertwiningMap whittakerRep
  /-- Linear evaluation functional `W ↦ W(1)` at the identity element of `G`. -/
  evalAtOne : Wmod →ₗ[K] K
  /-- Global maximal unipotent subgroup `N ≤ G`. -/
  unipotentSub : Subgroup G
  /-- Global nondegenerate unipotent character `ψ_N : N →* Kˣ`. -/
  psiChar : unipotentSub →* Kˣ
section CommRingUnfolding
variable {K G Acusp Wmod V : Type*} [CommRing K] [Group G] [AddCommGroup Acusp] [Module K Acusp]
  [AddCommGroup Wmod] [Module K Wmod] [AddCommGroup V] [Module K V]
/-- Linear map sending `ι : π →_G Acusp` to `v ↦ evalAtOne (whittakerTransform (ι v))`. -/
def whittakerFunctionalMap (ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod) (π : Representation K G
    V) : (π.IntertwiningMap ℰ.cuspRep) →ₗ[K] (V →ₗ[K] K) where
  toFun ι := { toFun := fun v ↦ ℰ.evalAtOne (ℰ.whittakerTransform (ι v))
               map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
               map_smul' := fun _ _ ↦ by
                 simp only [RingHom.id_apply]
                 rw [map_smul, map_smul, map_smul] }
  map_add' ι₁ ι₂ := LinearMap.ext fun v ↦ by
    change ℰ.evalAtOne (ℰ.whittakerTransform (ι₁ v + ι₂ v)) = ℰ.evalAtOne (ℰ.whittakerTransform (ι₁
      v)) + ℰ.evalAtOne (ℰ.whittakerTransform (ι₂ v))
    rw [map_add, map_add]
  map_smul' c ι := LinearMap.ext fun v ↦ by
    change ℰ.evalAtOne (ℰ.whittakerTransform (c • ι v)) = c • ℰ.evalAtOne (ℰ.whittakerTransform (ι
      v))
    rw [map_smul, map_smul]
/-- Pointwise evaluation of `whittakerFunctionalMap`. -/
@[scoped simp]
theorem whittakerFunctionalMap_apply (ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod) {π :
  Representation K G V} (ι : π.IntertwiningMap ℰ.cuspRep) (v : V) : whittakerFunctionalMap ℰ π ι v =
  ℰ.evalAtOne (ℰ.whittakerTransform (ι v)) := rfl
/-- Global cuspidal Whittaker unfolding law: injectivity, separation, and `(N, ψ_N)`-covariance. -/
def IsCuspidalWhittakerUnfolding (ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod) : Prop :=
  Function.Injective ℰ.whittakerTransform ∧ (∀ w : Wmod, (∀ g : G, ℰ.evalAtOne (ℰ.whittakerRep g w)
  = 0) → w = 0) ∧ (∀ (u : ℰ.unipotentSub) (w : Wmod), ℰ.evalAtOne (ℰ.whittakerRep u.1 w) =
  (ℰ.psiChar u : K) * ℰ.evalAtOne w)
/-- Every cuspidal intertwining map induces a global `(N, ψ_N)`-Whittaker functional on `π`. -/
theorem whittakerFunctionalMap_mem {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
  IsCuspidalWhittakerUnfolding ℰ) {π : Representation K G V} (ι : π.IntertwiningMap ℰ.cuspRep) :
  whittakerFunctionalMap ℰ π ι ∈ whittakerSubmodule ℰ.unipotentSub ℰ.psiChar π := fun u v ↦ by
  rw [whittakerFunctionalMap_apply, whittakerFunctionalMap_apply,
    Representation.IntertwiningMap.isIntertwining π ℰ.cuspRep ι u.1 v,
    Representation.IntertwiningMap.isIntertwining ℰ.cuspRep ℰ.whittakerRep ℰ.whittakerTransform u.1
    (ι v), hℰ.2.2 u (ℰ.whittakerTransform (ι v))]
/-- Canonical `K`-linear map `Hom_G(π, Acusp) →ₗ[K] Wh(N, ψ_N, π)`. -/
def cuspidalToWhittakerHom {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) (π : Representation K G V) : (π.IntertwiningMap ℰ.cuspRep) →ₗ[K]
    whittakerSubmodule ℰ.unipotentSub ℰ.psiChar π where
  toFun ι := ⟨whittakerFunctionalMap ℰ π ι, whittakerFunctionalMap_mem hℰ ι⟩
  map_add' ι₁ ι₂ := Subtype.ext (map_add (whittakerFunctionalMap ℰ π) ι₁ ι₂)
  map_smul' c ι := Subtype.ext (map_smul (whittakerFunctionalMap ℰ π) c ι)
/-- Injectivity of `cuspidalToWhittakerHom` under `IsCuspidalWhittakerUnfolding`. -/
theorem cuspidalToWhittakerHom_injective {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
  IsCuspidalWhittakerUnfolding ℰ) (π : Representation K G V) : Function.Injective
  (cuspidalToWhittakerHom hℰ π) := fun ι₁ ι₂ h12 ↦ by
  have hsub : cuspidalToWhittakerHom hℰ π (ι₁ - ι₂) = 0 := by rw [map_sub, h12, sub_self]
  suffices h0 : ι₁ - ι₂ = 0 from sub_eq_zero.mp h0
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
  change (ι₁ - ι₂) v = 0
  apply hℰ.1
  rw [map_zero]
  refine hℰ.2.1 _ fun g ↦ ?_
  have hev := congrArg (fun x : whittakerSubmodule _ _ _ ↦ x.1 (π g v)) hsub
  change ℰ.evalAtOne (ℰ.whittakerTransform ((ι₁ - ι₂) (π g v))) = 0 at hev
  rwa [Representation.IntertwiningMap.isIntertwining π ℰ.cuspRep (ι₁ - ι₂) g v,
    Representation.IntertwiningMap.isIntertwining ℰ.cuspRep ℰ.whittakerRep ℰ.whittakerTransform g
    ((ι₁ - ι₂) v)] at hev
/-- Canonical inclusion intertwining map `W.toRepresentation →_G ρ` of a subrepresentation `W`. -/
def subrepInclusion {A : Type*} [AddCommGroup A] [Module K A] {ρ : Representation K G A} (W :
    Subrepresentation ρ) : W.toRepresentation.IntertwiningMap ρ :=
  { toLinearMap := W.toSubmodule.subtype, isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
/-- The range of `subrepInclusion W` recovers `W`. -/
theorem range_subrepInclusion {A : Type*} [AddCommGroup A] [Module K A] {ρ : Representation K G A}
    (W : Subrepresentation ρ) : (subrepInclusion W).range = W :=
  Subrepresentation.toSubmodule_injective (Submodule.range_subtype W.toSubmodule)
end CommRingUnfolding
section FieldUnfolding
variable {K G Acusp Wmod V : Type*} [Field K] [Group G] [AddCommGroup Acusp] [Module K Acusp]
  [AddCommGroup Wmod] [Module K Wmod] [AddCommGroup V] [Module K V]
/-- **Shalika's Multiplicity One Proportionality Theorem** (Shalika 1974, Thm. 5.5, Bump 3.5.4). -/
theorem cuspidalIntertwining_existsUnique_smul {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {π : Representation K G V} (hmult : HasLocalWhittakerMultOne
    ℰ.unipotentSub ℰ.psiChar π) {ι₁ : π.IntertwiningMap ℰ.cuspRep} (hι₁ : ι₁ ≠ 0) (ι₂ :
    π.IntertwiningMap ℰ.cuspRep) : ∃! c : K, ι₂ = c • ι₁ := by
  have hinj := cuspidalToWhittakerHom_injective hℰ π
  have hΛ₁_ne : (cuspidalToWhittakerHom hℰ π ι₁).1 ≠ 0 := fun hz ↦ hι₁ (hinj ((Subtype.ext hz).trans
    (map_zero _).symm))
  rcases hmult (cuspidalToWhittakerHom hℰ π ι₁).1 (cuspidalToWhittakerHom hℰ π ι₁).2
    (cuspidalToWhittakerHom hℰ π ι₂).1 (cuspidalToWhittakerHom hℰ π ι₂).2 hΛ₁_ne with ⟨c, hc⟩
  have hceq : ι₂ = c • ι₁ := hinj ((Subtype.ext hc).trans (map_smul _ _ _).symm)
  refine ⟨c, hceq, fun c' hc' ↦ ?_⟩
  have hdiff : (c' - c) • ι₁ = 0 := by rw [sub_smul, ← hc', ← hceq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hι₁)
/-- Nonzero cuspidal embeddings `ι₁, ι₂ : π →_G Acusp` differ by a unit scalar in `Kˣ`. -/
theorem cuspidalIntertwining_exists_units_smul {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {π : Representation K G V} (hmult : HasLocalWhittakerMultOne
    ℰ.unipotentSub ℰ.psiChar π) {ι₁ ι₂ : π.IntertwiningMap ℰ.cuspRep} (hι₁ : ι₁ ≠ 0) (hι₂ : ι₂ ≠ 0)
    : ∃ u : Kˣ, ι₂ = (u : K) • ι₁ :=
  let ⟨c, hc⟩ := (cuspidalIntertwining_existsUnique_smul hℰ hmult hι₁ ι₂).exists
  ⟨Units.mk0 c (fun hz ↦ hι₂ (by rw [hc, hz, zero_smul])), hc⟩
/-- **Shalika's Cuspidal Multiplicity Bound** `Module.rank K (π.IntertwiningMap ℰ.cuspRep) ≤ 1`. -/
theorem cuspidalMultiplicity_rank_le_one {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {π : Representation K G V} (hmult : HasLocalWhittakerMultOne
    ℰ.unipotentSub ℰ.psiChar π) : Module.rank K (π.IntertwiningMap ℰ.cuspRep) ≤ 1 :=
  rank_le_one_of_smul_all (K := K) (M := π.IntertwiningMap ℰ.cuspRep) fun _ ι hι₀ ↦
    (cuspidalIntertwining_existsUnique_smul hℰ hmult hι₀ ι).exists
/-- **Cuspidal Multiplicity Dichotomy** `m_cusp(π) ∈ {0, 1}`. -/
theorem cuspidalMultiplicity_eq_zero_or_one {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {π : Representation K G V} (hmult : HasLocalWhittakerMultOne
    ℰ.unipotentSub ℰ.psiChar π) : Module.rank K (π.IntertwiningMap ℰ.cuspRep) = 0 ∨ Module.rank K
    (π.IntertwiningMap ℰ.cuspRep) = 1 := by
  by_cases h0 : Module.rank K (π.IntertwiningMap ℰ.cuspRep) = 0
  · exact Or.inl h0
  · exact Or.inr (le_antisymm (cuspidalMultiplicity_rank_le_one hℰ hmult) (not_lt.mp (mt
      Cardinal.lt_one_iff.mp h0)))
private theorem subrep_equiv_units_smul {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {W₁ W₂ : Subrepresentation ℰ.cuspRep} (hW₁ : W₁ ≠ ⊥) (hmult :
    HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar W₁.toRepresentation) (φ :
    W₁.toRepresentation.Equiv W₂.toRepresentation) : ∃ u : Kˣ, (subrepInclusion W₂).comp
    φ.toIntertwiningMap = (u : K) • subrepInclusion W₁ := by
  rcases (Submodule.ne_bot_iff W₁.toSubmodule).mp (fun hb ↦ hW₁
    (Subrepresentation.toSubmodule_injective hb)) with ⟨v₀, hv₀, hv₀_ne⟩
  exact cuspidalIntertwining_exists_units_smul hℰ hmult (fun hz ↦ hv₀_ne (congrArg (fun f ↦ f ⟨v₀,
    hv₀⟩) hz)) (fun hz ↦ hv₀_ne (congrArg Subtype.val (φ.toLinearEquiv.injective ((Subtype.ext
    (congrArg (fun f ↦ f ⟨v₀, hv₀⟩) hz)).trans (map_zero _).symm))))
/-- **Strict Cuspidal Subspace Equality** (Shalika 1974, Theorem 1.1): `W₁ ≃ W₂ → W₁ = W₂`. -/
theorem cuspidalSubrepresentation_eq_of_equiv {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {W₁ W₂ : Subrepresentation ℰ.cuspRep} (hmult :
    HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar W₁.toRepresentation) (φ :
    W₁.toRepresentation.Equiv W₂.toRepresentation) : W₁ = W₂ := by
  by_cases hbot : W₁ = ⊥
  · subst hbot
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff W₂.toSubmodule).mpr fun y
      hy ↦ ?_).symm
    let x : (⊥ : Subrepresentation ℰ.cuspRep).toSubmodule := φ.symm ⟨y, hy⟩
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot K).mp x.2)
    have hy_eq : (⟨y, hy⟩ : W₂.toSubmodule) = φ x := (φ.apply_symm_apply ⟨y, hy⟩).symm
    rw [hx0, map_zero] at hy_eq
    exact congrArg Subtype.val hy_eq
  · rcases subrep_equiv_units_smul hℰ hbot hmult φ with ⟨u, hu⟩
    refine Subrepresentation.toSubmodule_injective (Submodule.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦
      ?_⟩)
    · have heval : (φ ⟨x, hx⟩).1 = (u : K) • x := congrArg (fun f ↦ f ⟨x, hx⟩) hu
      have hx_eq : x = ((u⁻¹ : Kˣ) : K) • (φ ⟨x, hx⟩).1 := by
        rw [heval, smul_smul, Units.inv_mul, one_smul]
      exact hx_eq ▸ W₂.toSubmodule.smul_mem ((u⁻¹ : Kˣ) : K) (φ ⟨x, hx⟩).2
    · let w : W₁.toSubmodule := φ.symm ⟨x, hx⟩
      have heval : (φ w).1 = (u : K) • w.1 := congrArg (fun f ↦ f w) hu
      have hφw : (φ w).1 = x := congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)
      exact (hφw ▸ heval) ▸ W₁.toSubmodule.smul_mem (u : K) w.2
/-- Every `G`-automorphism of a nonzero cuspidal `W` with Whittaker multiplicity `≤ 1` is scalar. -/
theorem cuspidalSelfEquiv_eq_smul {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {W : Subrepresentation ℰ.cuspRep} (hW : W ≠ ⊥) (hmult :
    HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar W.toRepresentation) (φ :
    W.toRepresentation.Equiv W.toRepresentation) : ∃ u : Kˣ, ∀ x : W.toSubmodule, φ x = (u : K) • x
    :=
  let ⟨u, hu⟩ := subrep_equiv_units_smul hℰ hW hmult φ
  ⟨u, fun x ↦ Subtype.ext (congrArg (fun f ↦ f x) hu)⟩
/-- Equivariant projection `ρ →_G W₁.toRepresentation` onto `W₁` along `Wcompl`. -/
noncomputable def projectionOntoIntertwining {A : Type*} [AddCommGroup A] [Module K A] {ρ :
    Representation K G A} (W₁ Wcompl : Subrepresentation ρ) (hc : IsCompl W₁.toSubmodule
    Wcompl.toSubmodule) : ρ.IntertwiningMap W₁.toRepresentation where
  toLinearMap := W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc
  isIntertwining' g := LinearMap.ext fun v ↦ by
    let pq := (Submodule.prodEquivOfIsCompl W₁.toSubmodule Wcompl.toSubmodule hc).symm v
    have hv : pq.1.1 + pq.2.1 = v := (Submodule.prodEquivOfIsCompl W₁.toSubmodule Wcompl.toSubmodule
      hc).apply_symm_apply v
    have hproj_v : W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc v = pq.1 := by
      rw [← hv, map_add, Submodule.projectionOnto_apply_of_mem_left hc pq.1.2,
        Submodule.projectionOnto_apply_of_mem_right hc pq.2.2, add_zero]
    change W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc (ρ g v) = W₁.toRepresentation g
      (W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc v)
    rw [hproj_v, ← hv, map_add, map_add, Submodule.projectionOnto_apply_of_mem_left hc
      (W₁.apply_mem_toSubmodule g pq.1.2), Submodule.projectionOnto_apply_of_mem_right hc
      (Wcompl.apply_mem_toSubmodule g pq.2.2), add_zero]
    rfl
/-- Pointwise evaluation of `projectionOntoIntertwining`. -/
theorem projectionOntoIntertwining_apply {A : Type*} [AddCommGroup A] [Module K A] {ρ :
  Representation K G A} (W₁ Wcompl : Subrepresentation ρ) (hc : IsCompl W₁.toSubmodule
  Wcompl.toSubmodule) (v : A) : projectionOntoIntertwining W₁ Wcompl hc v =
  W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc v := rfl
/-- Equivariant linear idempotent projector `ρ →_G ρ` onto `W₁` along `Wcompl`. -/
noncomputable def isotypicProjector {A : Type*} [AddCommGroup A] [Module K A] {ρ : Representation K
  G A} (W₁ Wcompl : Subrepresentation ρ) (hc : IsCompl W₁.toSubmodule Wcompl.toSubmodule) :
  ρ.IntertwiningMap ρ := (subrepInclusion W₁).comp (projectionOntoIntertwining W₁ Wcompl hc)
/-- Idempotence `P ∘ P = P` of `isotypicProjector`. -/
@[scoped simp]
theorem isotypicProjector_comp_self {A : Type*} [AddCommGroup A] [Module K A] {ρ : Representation K
  G A} (W₁ Wcompl : Subrepresentation ρ) (hc : IsCompl W₁.toSubmodule Wcompl.toSubmodule) :
  (isotypicProjector W₁ Wcompl hc).comp (isotypicProjector W₁ Wcompl hc) = isotypicProjector W₁
  Wcompl hc := Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ congrArg Subtype.val
  (Submodule.projectionOnto_apply_left hc (W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc v)))
/-- Canonical realization-independence of `isotypicProjector` across isomorphic copies. -/
theorem isotypicProjector_eq_self_of_equiv {ℰ : CuspidalWhittakerEmbedding K G Acusp Wmod} (hℰ :
    IsCuspidalWhittakerUnfolding ℰ) {W₁ Wcompl W₂ : Subrepresentation ℰ.cuspRep} (hc : IsCompl
    W₁.toSubmodule Wcompl.toSubmodule) (hmult : HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar
    W₁.toRepresentation) (φ : W₁.toRepresentation.Equiv W₂.toRepresentation) {x : Acusp} (hx : x ∈
    W₂.toSubmodule) : isotypicProjector W₁ Wcompl hc x = x := by
  have hx₁ : x ∈ W₁.toSubmodule := (congrArg Subrepresentation.toSubmodule
    (cuspidalSubrepresentation_eq_of_equiv hℰ hmult φ)).symm ▸ hx
  change ((W₁.toSubmodule.projectionOnto Wcompl.toSubmodule hc x) : Acusp) = x
  rw [Submodule.projectionOnto_apply_of_mem_left hc hx₁]
end FieldUnfolding
section UnitaryOrthogonality
variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
/-- Unitary `G`-representation predicate with respect to an inner product over `𝕜`. -/
def IsUnitaryRep (ρ : Representation 𝕜 G A) : Prop := ∀ (g : G) (x y : A), inner 𝕜 (ρ g x) (ρ g y) =
  inner 𝕜 x y
private def orthogonalComplSubrep {ρ : Representation 𝕜 G A} (hunit : IsUnitaryRep ρ) (W :
    Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := W.toSubmoduleᗮ
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hgg : ρ g (ρ g⁻¹ w) = w := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    exact (hgg ▸ hunit g (ρ g⁻¹ w) v).trans (hv (ρ g⁻¹ w) (W.apply_mem_toSubmodule g⁻¹ hw))
/-- **Unitary Spectral Orthogonality** of non-isomorphic irreducible unitary subrepresentations. -/
theorem inner_eq_zero_of_isEmpty_equiv {ρ : Representation 𝕜 G A} (hunit : IsUnitaryRep ρ) {W₁ W₂ :
    Subrepresentation ρ} [W₁.toSubmodule.HasOrthogonalProjection] [Representation.IsIrreducible
    W₁.toRepresentation] [Representation.IsIrreducible W₂.toRepresentation] [IsEmpty
    (W₂.toRepresentation.Equiv W₁.toRepresentation)] {x y : A} (hx : x ∈ W₁.toSubmodule) (hy : y ∈
    W₂.toSubmodule) : inner 𝕜 x y = 0 := by
  let T : W₂.toRepresentation.IntertwiningMap W₁.toRepresentation := (projectionOntoIntertwining W₁
    (orthogonalComplSubrep hunit W₁) W₁.toSubmodule.isCompl_orthogonal).comp (subrepInclusion W₂)
  have hproj0 : W₁.toSubmodule.projectionOnto W₁.toSubmoduleᗮ W₁.toSubmodule.isCompl_orthogonal y =
    0 := congrArg (fun f ↦ f ⟨y, hy⟩) (Subsingleton.elim T 0)
  exact Submodule.inner_right_of_mem_orthogonal hx ((Submodule.projectionOnto_apply_eq_zero_iff
    W₁.toSubmodule.isCompl_orthogonal).mp hproj0)
/-- **Complete Cuspidal Hilbert Spectral Dichotomy**: equality `W₁ = W₂` or orthogonality. -/
theorem cuspidal_eq_or_orthogonal {Wmod : Type*} [AddCommGroup Wmod] [Module 𝕜 Wmod] {ℰ :
    CuspidalWhittakerEmbedding 𝕜 G A Wmod} (hℰ : IsCuspidalWhittakerUnfolding ℰ) (hunit :
    IsUnitaryRep ℰ.cuspRep) {W₁ W₂ : Subrepresentation ℰ.cuspRep}
    [W₁.toSubmodule.HasOrthogonalProjection] [Representation.IsIrreducible W₁.toRepresentation]
    [Representation.IsIrreducible W₂.toRepresentation] (hmult : HasLocalWhittakerMultOne
    ℰ.unipotentSub ℰ.psiChar W₁.toRepresentation) : W₁ = W₂ ∨ ∀ x ∈ W₁.toSubmodule, ∀ y ∈
    W₂.toSubmodule, inner 𝕜 x y = 0 := by
  by_cases hne : Nonempty (W₁.toRepresentation.Equiv W₂.toRepresentation)
  · rcases hne with ⟨φ⟩
    exact Or.inl (cuspidalSubrepresentation_eq_of_equiv hℰ hmult φ)
  · have hemp : IsEmpty (W₂.toRepresentation.Equiv W₁.toRepresentation) := ⟨fun ψ ↦ hne ⟨ψ.symm⟩⟩
    exact Or.inr fun _ hx _ hy ↦ inner_eq_zero_of_isEmpty_equiv hunit hx hy
end UnitaryOrthogonality
end CuspidalMultiplicityOne
/-! ### 4. Outside-S Satake Trace Rigidity and Global Adelic GL_n(𝔸_E) Theorems -/
section SatakeAndAdelic
/-- Unramified local inverse Euler determinant `det(I_n - X • A)` for `A ∈ GL_n(K)`. -/
def localInvEulerDet {K : Type*} [CommRing K] {n : ℕ} (A : GL (Fin n) K) (X : K) : K := Matrix.det
  (1 - X • A.val)
/-- Rank-`2` Newton trace identity expressing `det(I_2 - X • A)` from `tr(A)` and `tr(A^2)`. -/
theorem localInvEulerDet_fin_two_eq_newton {K : Type*} [Field K] [CharZero K] (A : GL (Fin 2) K)
    (X : K) : localInvEulerDet A X = 1 - Matrix.trace A.val * X + (2 : K)⁻¹ * (Matrix.trace A.val ^
    2 - Matrix.trace (A.val ^ 2)) * X ^ 2 := by
  have htr : Matrix.trace A.val ^ 2 - Matrix.trace (A.val ^ 2) = 2 * Matrix.det A.val := by
    rw [sq A.val, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  rw [htr, inv_mul_cancel_left₀ (two_ne_zero (α := K))]
  unfold localInvEulerDet
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠
    1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul]
  ring
/-- Unramified diagonal Rankin-Selberg inverse Euler factor for `A, B ∈ GL_n(K)`. -/
def diagRankinSelbergFactor {K : Type*} [CommRing K] {n : ℕ} (A B : GL (Fin n) K) (X : K) : K := ∏ i
  : Fin n, ∏ j : Fin n, (1 - X * (A.val i i * (B⁻¹).val j j))
/-- Punctured simple-pole residue recovery at `s ≠ 1` over an arbitrary field `K`. -/
theorem puncturedPoleResidue_iff_ne_zero {K : Type*} [Field K] {s Lval r : K} (hs : s ≠ 1) (hpole :
    (s - 1) * Lval = r) : Lval = r * (s - 1)⁻¹ ∧ (r ≠ 0 ↔ Lval ≠ 0) :=
  let hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  ⟨hpole ▸ (mul_comm (s - 1) Lval ▸ (mul_inv_cancel_right₀ hs1 Lval).symm),
    hpole ▸ ⟨fun hr hL ↦ hr (by rw [hL, mul_zero]), mul_ne_zero hs1⟩⟩
/-- Pure-data unramified Satake assignment over an ambient cuspidal Whittaker embedding. -/
structure SatakeCuspidalHom (K ι : Type*) (n : ℕ) (G Acusp Wmod : Type*) [Field K] [Group G]
    [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] where
  /-- Underlying global cuspidal Whittaker embedding on `G`. -/
  unfolding : CuspidalWhittakerEmbedding K G Acusp Wmod
  /-- Finite set `S` of ramified places. -/
  ramifiedSet : Finset ι
  /-- Local residue cardinality `q_v` at each place `v`. -/
  residueCard : ι → ℕ
  /-- Unramified Satake conjugacy matrix representative `t_v(W) ∈ GL_n(K)`. -/
  satakeClass : Subrepresentation unfolding.cuspRep → ι → GL (Fin n) K
/-- Outside-`T` unramified Satake prime-power trace agreement (`2 ≤ q_v`, `1 ≤ m`, `S ⊆ T`). -/
def HasOutsideSSatakeAgreement {K ι : Type*} {n : ℕ} {G Acusp Wmod : Type*} [Field K] [Group G]
    [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] (𝒮 : SatakeCuspidalHom
    K ι n G Acusp Wmod) (T : Finset ι) (W₁ W₂ : Subrepresentation 𝒮.unfolding.cuspRep) : Prop :=
  𝒮.ramifiedSet ⊆ T ∧ (∀ v : ι, v ∉ T → 2 ≤ 𝒮.residueCard v) ∧ (∀ v : ι, v ∉ T → ∀ m : ℕ, 1 ≤ m →
  Matrix.trace ((𝒮.satakeClass W₁ v).val ^ m) = Matrix.trace ((𝒮.satakeClass W₂ v).val ^ m))
/-- Jacquet-Shalika Rankin-Selberg rigidity on a collection `C` of cuspidal subrepresentations. -/
def IsRankinSelbergRigid {K ι : Type*} {n : ℕ} {G Acusp Wmod : Type*} [Field K] [Group G]
    [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] (𝒮 : SatakeCuspidalHom
    K ι n G Acusp Wmod) (C : Set (Subrepresentation 𝒮.unfolding.cuspRep)) : Prop :=
  IsCuspidalWhittakerUnfolding 𝒮.unfolding ∧ (∀ W ∈ C, HasLocalWhittakerMultOne
  𝒮.unfolding.unipotentSub 𝒮.unfolding.psiChar W.toRepresentation) ∧ (∀ W₁ ∈ C, ∀ W₂ ∈ C, ∀ T :
  Finset ι, HasOutsideSSatakeAgreement 𝒮 T W₁ W₂ → Nonempty (W₁.toRepresentation.Equiv
  W₂.toRepresentation))
/-- **Jacquet-Shalika + Shalika Strong Multiplicity One Subspace Upgrade** (`W₁ = W₂`). -/
theorem satakeAgreement_imp_subspace_eq {K ι : Type*} {n : ℕ} {G Acusp Wmod : Type*} [Field K]
    [Group G] [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] {𝒮 :
    SatakeCuspidalHom K ι n G Acusp Wmod} {C : Set (Subrepresentation 𝒮.unfolding.cuspRep)} (hrigid
    : IsRankinSelbergRigid 𝒮 C) {W₁ W₂ : Subrepresentation 𝒮.unfolding.cuspRep} (hW₁ : W₁ ∈ C) (hW₂
    : W₂ ∈ C) {T : Finset ι} (hsat : HasOutsideSSatakeAgreement 𝒮 T W₁ W₂) : W₁ = W₂ ∧
    W₁.toSubmodule = W₂.toSubmodule := by
  rcases hrigid.2.2 W₁ hW₁ W₂ hW₂ T hsat with ⟨φ⟩
  have heq : W₁ = W₂ := cuspidalSubrepresentation_eq_of_equiv hrigid.1 (hrigid.2.1 W₁ hW₁) φ
  exact ⟨heq, congrArg Subrepresentation.toSubmodule heq⟩
/-- **Global Adelic Cuspidal Multiplicity One on `GL_n(𝔸_E)`** (Shalika 1974, Theorem 5.5). -/
theorem adelicCuspidalMultOne (E : Type*) [Field E] [NumberField E] {K Acusp Wmod V : Type*} [Field
  K] [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] [AddCommGroup V]
  [Module K V] {n : ℕ} (hn : 1 ≤ n) {ℰ : CuspidalWhittakerEmbedding K (GL (Fin n)
  (NumberField.AdeleRing (NumberField.RingOfIntegers E) E)) Acusp Wmod} (hℰ :
  IsCuspidalWhittakerUnfolding ℰ) {π : Representation K (GL (Fin n) (NumberField.AdeleRing
  (NumberField.RingOfIntegers E) E)) V} (hmult : HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar
  π) : Function.Injective ((adelicPrincipalHom E n).comp (Matrix.GeneralLinearGroup.scalar (Fin n)))
  ∧ Module.rank K (π.IntertwiningMap ℰ.cuspRep) ≤ 1 ∧ ∀ ι₁ ι₂ : π.IntertwiningMap ℰ.cuspRep, ι₁ ≠ 0
  → ∃! c : K, ι₂ = c • ι₁ := ⟨adelicScalarCenter_injective E hn, cuspidalMultiplicity_rank_le_one hℰ
  hmult, fun _ ι₂ hι₁ ↦ cuspidalIntertwining_existsUnique_smul hℰ hmult hι₁ ι₂⟩
/-- **Global Adelic Cuspidal Subspace Equality on `GL_n(𝔸_E)`** (Shalika 1974, Theorem 1.1). -/
theorem adelicCuspidalSubspaceEq (E : Type*) [Field E] [NumberField E] {K Acusp Wmod : Type*} [Field
    K] [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] {n : ℕ} {ℰ :
    CuspidalWhittakerEmbedding K (GL (Fin n) (NumberField.AdeleRing (NumberField.RingOfIntegers E)
    E)) Acusp Wmod} (hℰ : IsCuspidalWhittakerUnfolding ℰ) {W₁ W₂ : Subrepresentation ℰ.cuspRep}
    (hmult : HasLocalWhittakerMultOne ℰ.unipotentSub ℰ.psiChar W₁.toRepresentation) (φ :
    W₁.toRepresentation.Equiv W₂.toRepresentation) : W₁ = W₂ ∧ W₁.toSubmodule = W₂.toSubmodule :=
  let heq := cuspidalSubrepresentation_eq_of_equiv hℰ hmult φ
  ⟨heq, congrArg Subrepresentation.toSubmodule heq⟩
/-- **Global Adelic Strong Multiplicity One Subspace Equality** (Jacquet-Shalika 1981). -/
theorem adelicStrongMultOneSubspaceEq (E : Type*) [Field E] [NumberField E] {K Acusp Wmod : Type*}
    [Field K] [AddCommGroup Acusp] [Module K Acusp] [AddCommGroup Wmod] [Module K Wmod] {n : ℕ} {𝒮 :
    SatakeCuspidalHom K (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) n (GL
    (Fin n) (NumberField.AdeleRing (NumberField.RingOfIntegers E) E)) Acusp Wmod} {C : Set
    (Subrepresentation 𝒮.unfolding.cuspRep)} (hrigid : IsRankinSelbergRigid 𝒮 C) {W₁ W₂ :
    Subrepresentation 𝒮.unfolding.cuspRep} (hW₁ : W₁ ∈ C) (hW₂ : W₂ ∈ C) {T : Finset
    (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))} (hsat :
    HasOutsideSSatakeAgreement 𝒮 T W₁ W₂) : W₁ = W₂ ∧ W₁.toSubmodule = W₂.toSubmodule :=
  satakeAgreement_imp_subspace_eq hrigid hW₁ hW₂ hsat
end SatakeAndAdelic
/-! ### 5. Concrete Steinberg Ground Producers and Sharpness Counterexamples -/
section GroundAndSharpness
/-- Nontrivial additive character `ZMod 2 → ℚˣ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def zmod2SignAddChar : AddChar (ZMod 2) ℚˣ :=
  { toFun := fun x ↦ if x = 0 then 1 else -1, map_zero_eq_one' := rfl,
    map_add_eq_mul' := fun a b ↦ Units.ext (by
      by_cases ha : a = 0
      · simp [ha]
      · by_cases hb : b = 0
        · simp [ha, hb]
        · rw [(by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha,
              (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) b hb]
          simp [(by decide : (1 : ZMod 2) ≠ 0), (by decide : (1 + 1 : ZMod 2) = 0)]) }
/-- Upper unitriangular shear matrix in `upperUnipotentSubgroup (ZMod 2) 2`. -/
def zmod2Shear : upperUnipotentSubgroup (ZMod 2) 2 :=
  ⟨{ val := Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0,
     inv := Matrix.of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0,
     val_inv := by decide, inv_val := by decide },
    ⟨fun _ ↦ by simp, fun _ _ hij ↦ by simp [not_le.mpr hij],
      fun _ ↦ by simp, fun _ _ hij ↦ by simp [not_le.mpr hij]⟩⟩
/-- Nontrivial unipotent character `N_2(𝔽_2) →* ℚˣ` attached to `zmod2SignAddChar`. -/
def zmod2PsiChar : upperUnipotentSubgroup (ZMod 2) 2 →* ℚˣ := unipotentAddCharHom 2 zmod2SignAddChar
/-- `zmod2PsiChar` evaluates to `-1` at `zmod2Shear` and `zmod2SignAddChar 1 = -1`. -/
theorem zmod2PsiChar_shear : (zmod2SignAddChar 1 : ℚ) = -1 ∧ (zmod2PsiChar zmod2Shear : ℚ) = -1 :=
  ⟨rfl, (congrArg (fun x : ZMod 2 ↦ ((zmod2SignAddChar x : ℚˣ) : ℚ))
    (Fin.sum_univ_two _)).trans rfl⟩
private theorem upperUnipotent_zmod2_eq_one_or_shear (u : upperUnipotentSubgroup (ZMod 2) 2) : u = 1
    ∨ u = zmod2Shear := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (u.1.val 0 1) with h0 | h1
  · exact Or.inl (Subtype.ext (Units.ext (Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨u.2.1 0, h0⟩, Fin.forall_fin_two.mpr ⟨u.2.2.1 1 0 (by decide), u.2.1 1⟩⟩))))
  · exact Or.inr (Subtype.ext (Units.ext (Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨u.2.1 0, h1⟩, Fin.forall_fin_two.mpr ⟨u.2.2.1 1 0 (by decide), u.2.1 1⟩⟩))))
/-- Left-inverse permutation representation of `GL_2(𝔽_2)` on `(Fin 2 → ZMod 2) → ℚ`. -/
def projPermRep : Representation ℚ (GL (Fin 2) (ZMod 2)) ((Fin 2 → ZMod 2) → ℚ) :=
  { toFun := fun g ↦
      { toFun := fun f v ↦ f (Matrix.mulVec (g⁻¹).val v),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    map_one' := LinearMap.ext fun f ↦ funext fun v ↦ congrArg f (Matrix.one_mulVec v),
    map_mul' := fun g h ↦ LinearMap.ext fun f ↦ funext fun v ↦ congrArg f
      (by rw [mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]) }
/-- Two-dimensional cuspidal Steinberg subrepresentation of `projPermRep`. -/
def steinbergSubrep : Subrepresentation projPermRep where
  toSubmodule :=
    { carrier := {f | f 0 = 0 ∧ (∑ v : Fin 2 → ZMod 2, f v) = 0}
      add_mem' := fun {f₁ f₂} ⟨h10, h1s⟩ ⟨h20, h2s⟩ ↦ ⟨by simp [h10, h20], by
        change (∑ v : Fin 2 → ZMod 2, (f₁ v + f₂ v)) = 0
        rw [Finset.sum_add_distrib, h1s, h2s, add_zero]⟩
      zero_mem' := ⟨rfl, by simp⟩
      smul_mem' := fun c {f} ⟨h0, hs⟩ ↦ ⟨by simp [h0], by
        change (∑ v : Fin 2 → ZMod 2, c * f v) = 0
        rw [← Finset.mul_sum, hs, mul_zero]⟩ }
  apply_mem_toSubmodule g f hf := ⟨(congrArg f (Matrix.mulVec_zero (g⁻¹).val)).trans hf.1, by
    let e : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun v ↦ Matrix.mulVec (g⁻¹).val v, invFun := fun v ↦ Matrix.mulVec g.val v,
        left_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec],
        right_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] }
    exact Equiv.sum_comp e f ▸ hf.2⟩
private theorem fin2_zmod2_cases : ∀ v : Fin 2 → ZMod 2, v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v =
  ![1, 1] := by decide
private theorem sum_fin2_zmod2 (f : (Fin 2 → ZMod 2) → ℚ) : (∑ v : Fin 2 → ZMod 2, f v) = f 0 + f
    ![1, 0] + f ![0, 1] + f ![1, 1] := by
  have hbij : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, ![1, 0], ![0, 1], ![1, 1]} := by decide
  rw [hbij, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by
    decide), Finset.sum_singleton]
  ring
/-- Alternating Steinberg basis vector `δ_{(0, 1)} - δ_{(1, 1)}`. -/
def steinbergAltVec : steinbergSubrep.toSubmodule := ⟨fun v ↦ if v = ![0, 1] then 1 else if v = ![1,
  1] then -1 else 0, ⟨rfl, by
    rw [sum_fin2_zmod2]
    simp [(by decide : (0 : Fin 2 → ZMod 2) ≠ ![0, 1]), (by decide : (0 : Fin 2 → ZMod 2) ≠ ![1,
      1])]⟩⟩
/-- Unipotent-fixed Steinberg basis vector `δ_{(0, 1)} + δ_{(1, 1)} - 2 δ_{(1, 0)}`. -/
def steinbergSymVec : steinbergSubrep.toSubmodule := ⟨fun v ↦ if v = ![0, 1] then 1 else if v = ![1,
  1] then 1 else if v = ![1, 0] then -2 else 0, ⟨rfl, by
      rw [sum_fin2_zmod2]
      simp [(by decide : (0 : Fin 2 → ZMod 2) ≠ ![0, 1]), (by decide : (0 : Fin 2 → ZMod 2) ≠ ![1,
        1]), (by decide : (0 : Fin 2 → ZMod 2) ≠ ![1, 0])]
      ring⟩⟩
/-- Both Steinberg basis vectors belong to `steinbergSubrep`. -/
theorem steinbergBasis_mem_steinbergSubrep : (steinbergAltVec : (Fin 2 → ZMod 2) → ℚ) ∈
    steinbergSubrep ∧ (steinbergSymVec : (Fin 2 → ZMod 2) → ℚ) ∈ steinbergSubrep :=
  ⟨steinbergAltVec.2, steinbergSymVec.2⟩
private theorem steinbergAlt_vals : steinbergAltVec.1 ![1, 0] = 0 ∧ steinbergAltVec.1 ![0, 1] = 1 ∧
  steinbergAltVec.1 ![1, 1] = -1 := by simp [steinbergAltVec]
private theorem steinbergSym_vals : steinbergSymVec.1 ![1, 0] = -2 ∧ steinbergSymVec.1 ![0, 1] = 1 ∧
  steinbergSymVec.1 ![1, 1] = 1 := by simp [steinbergSymVec]
private theorem steinberg_eq_of_vals {f g : steinbergSubrep.toSubmodule} (h10 : f.1 ![1, 0] = g.1
    ![1, 0]) (h01 : f.1 ![0, 1] = g.1 ![0, 1]) (h11 : f.1 ![1, 1] = g.1 ![1, 1]) : f = g :=
  Subtype.ext (funext fun v ↦ by
  rcases fin2_zmod2_cases v with rfl | rfl | rfl | rfl
  · exact f.2.1.trans g.2.1.symm
  · exact h10
  · exact h01
  · exact h11)
private theorem steinberg_comb_vals (a b : ℚ) : (a • steinbergSymVec + b • steinbergAltVec).1 ![1,
  0] = a * -2 ∧ (a • steinbergSymVec + b • steinbergAltVec).1 ![0, 1] = a + b ∧ (a • steinbergSymVec
  + b • steinbergAltVec).1 ![1, 1] = a + -b := ⟨by simp [steinbergSymVec, steinbergAltVec], by simp
  [steinbergSymVec, steinbergAltVec], by simp [steinbergSymVec, steinbergAltVec]⟩
private theorem steinberg_basis_decomp (f : steinbergSubrep.toSubmodule) : f = ((2 : ℚ)⁻¹ * (f.1
    ![0, 1] + f.1 ![1, 1])) • steinbergSymVec + ((2 : ℚ)⁻¹ * (f.1 ![0, 1] - f.1 ![1, 1])) •
    steinbergAltVec := by
  have hfns := f.2.2
  rw [sum_fin2_zmod2, f.2.1, zero_add] at hfns
  have hc := steinberg_comb_vals ((2 : ℚ)⁻¹ * (f.1 ![0, 1] + f.1 ![1, 1])) ((2 : ℚ)⁻¹ * (f.1 ![0, 1]
    - f.1 ![1, 1]))
  exact steinberg_eq_of_vals (by linarith [hc.1]) (by linarith [hc.2.1]) (by linarith [hc.2.2])
/-- Normalized local Whittaker functional `(2 : ℚ)⁻¹ * (f(0, 1) - f(1, 1))` on `steinbergSubrep`. -/
def steinbergWhittakerLinear : steinbergSubrep.toSubmodule →ₗ[ℚ] ℚ :=
  { toFun := fun f ↦ (2 : ℚ)⁻¹ * (f.1 ![0, 1] - f.1 ![1, 1]),
    map_add' := fun f₁ f₂ ↦ by
      change (2 : ℚ)⁻¹ * ((f₁.1 ![0, 1] + f₂.1 ![0, 1]) - (f₁.1 ![1, 1] + f₂.1 ![1, 1])) = _
      ring,
    map_smul' := fun c f ↦ by
      change (2 : ℚ)⁻¹ * (c * f.1 ![0, 1] - c * f.1 ![1, 1]) = c * (_ * _)
      ring }
/-- Evaluation of `steinbergWhittakerLinear` on `steinbergAltVec` (`= 1`) and `steinbergSymVec`. -/
theorem steinbergWhittakerLinear_basis : steinbergWhittakerLinear steinbergAltVec = 1 ∧
  steinbergWhittakerLinear steinbergSymVec = 0 := ⟨by
  change (2 : ℚ)⁻¹ * (steinbergAltVec.1 ![0, 1] - steinbergAltVec.1 ![1, 1]) = 1
  norm_num [steinbergAlt_vals.2.1, steinbergAlt_vals.2.2], by
  change (2 : ℚ)⁻¹ * (steinbergSymVec.1 ![0, 1] - steinbergSymVec.1 ![1, 1]) = 0
  norm_num [steinbergSym_vals.2.1, steinbergSym_vals.2.2]⟩
/-- `steinbergWhittakerLinear` is an `(N_2(𝔽_2), zmod2PsiChar)`-Whittaker functional. -/
theorem isWhittakerFunctional_steinberg : IsWhittakerFunctional (upperUnipotentSubgroup (ZMod 2) 2)
  zmod2PsiChar steinbergSubrep.toRepresentation steinbergWhittakerLinear := fun u f ↦ by
  rcases upperUnipotent_zmod2_eq_one_or_shear u with rfl | rfl
  · rw [Subgroup.coe_one, map_one, map_one, one_apply_eq_self, Units.val_one, one_mul]
  · rw [zmod2PsiChar_shear.2]
    change (2 : ℚ)⁻¹ * (f.1 (Matrix.mulVec (zmod2Shear.1⁻¹).val ![0, 1]) - f.1 (Matrix.mulVec
      (zmod2Shear.1⁻¹).val ![1, 1])) = (-1 : ℚ) * (_ * _)
    rw [(by decide : Matrix.mulVec (zmod2Shear.1⁻¹).val ![0, 1] = ![1, 1]), (by decide :
      Matrix.mulVec (zmod2Shear.1⁻¹).val ![1, 1] = ![0, 1])]
    ring
private theorem steinberg_shear_action : steinbergSubrep.toRepresentation zmod2Shear.1
    steinbergSymVec = steinbergSymVec ∧ steinbergSubrep.toRepresentation zmod2Shear.1
    steinbergAltVec = -steinbergAltVec := by
  have ha := steinbergAlt_vals
  have hs := steinbergSym_vals
  have hm10 : Matrix.mulVec (zmod2Shear.1⁻¹).val ![1, 0] = ![1, 0] := by decide
  have hm01 : Matrix.mulVec (zmod2Shear.1⁻¹).val ![0, 1] = ![1, 1] := by decide
  have hm11 : Matrix.mulVec (zmod2Shear.1⁻¹).val ![1, 1] = ![0, 1] := by decide
  refine ⟨steinberg_eq_of_vals (congrArg steinbergSymVec.1 hm10) ((congrArg steinbergSymVec.1
    hm01).trans (hs.2.2.trans hs.2.1.symm)) ((congrArg steinbergSymVec.1 hm11).trans (hs.2.1.trans
    hs.2.2.symm)), steinberg_eq_of_vals ((congrArg steinbergAltVec.1 hm10).trans (ha.1.trans (by
    simp [ha.1]))) ((congrArg steinbergAltVec.1 hm01).trans (ha.2.2.trans (by simp [ha.2.1]))) ?_⟩
  exact (congrArg steinbergAltVec.1 hm11).trans (ha.2.1.trans (by
    change (1 : ℚ) = -steinbergAltVec.1 ![1, 1]
    norm_num [ha.2.2]))
/-- Local Whittaker multiplicity one holds on the irreducible Steinberg representation. -/
theorem hasLocalWhittakerMultOne_steinberg : HasLocalWhittakerMultOne (upperUnipotentSubgroup (ZMod
  2) 2) zmod2PsiChar steinbergSubrep.toRepresentation := fun Λ₁ hΛ₁ Λ₂ hΛ₂ hne₁ ↦ by
  have hkill : ∀ Λ ∈ whittakerSubmodule (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar
    steinbergSubrep.toRepresentation, ∀ f : steinbergSubrep.toSubmodule, Λ f = Λ steinbergAltVec *
    steinbergWhittakerLinear f := fun Λ hΛ f ↦ by
      have hcov := hΛ zmod2Shear steinbergSymVec
      rw [steinberg_shear_action.1, zmod2PsiChar_shear.2] at hcov
      have hsym0 : Λ steinbergSymVec = 0 := by linarith
      conv_lhs => rw [steinberg_basis_decomp f]
      rw [map_add, map_smul, map_smul, hsym0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
      change (2 : ℚ)⁻¹ * (f.1 ![0, 1] - f.1 ![1, 1]) * Λ steinbergAltVec = Λ steinbergAltVec * ((2 :
        ℚ)⁻¹ * (f.1 ![0, 1] - f.1 ![1, 1]))
      ring
  have h1alt : Λ₁ steinbergAltVec ≠ 0 := fun hz ↦ hne₁ (LinearMap.ext fun f ↦ by
    rw [LinearMap.zero_apply, hkill Λ₁ hΛ₁ f, hz, zero_mul])
  refine ⟨Λ₂ steinbergAltVec * (Λ₁ steinbergAltVec)⁻¹, LinearMap.ext fun f ↦ ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, hkill Λ₁ hΛ₁ f, hkill Λ₂ hΛ₂ f]
  calc
    Λ₂ steinbergAltVec * steinbergWhittakerLinear f
      = Λ₂ steinbergAltVec * ((Λ₁ steinbergAltVec)⁻¹ * Λ₁ steinbergAltVec) *
          steinbergWhittakerLinear f := by rw [inv_mul_cancel₀ h1alt, mul_one]
    _ = _ := by ring
private def zmod2Swap : GL (Fin 2) (ZMod 2) :=
  { val := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1,
    inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1,
    val_inv := by decide, inv_val := by decide }
private theorem steinberg_top_ne_bot : (⊤ : Subrepresentation steinbergSubrep.toRepresentation) ≠ ⊥
    := fun h ↦ by
  have hm : steinbergAltVec ∈ (⊤ : Subrepresentation steinbergSubrep.toRepresentation) := trivial
  rw [h] at hm
  exact one_ne_zero (steinbergWhittakerLinear_basis.1.symm.trans ((congrArg steinbergWhittakerLinear
    ((Submodule.mem_bot ℚ).mp hm)).trans (map_zero _)))
/-- The Steinberg representation `steinbergSubrep.toRepresentation` over `ℚ` is irreducible. -/
theorem isIrreducible_steinberg : Representation.IsIrreducible steinbergSubrep.toRepresentation :=
  { exists_pair_ne := ⟨⊥, ⊤, steinberg_top_ne_bot.symm⟩,
    eq_bot_or_eq_top := fun W ↦ by
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right
        rcases (Submodule.ne_bot_iff W.toSubmodule).mp (fun hb ↦ hbot
          (Subrepresentation.toSubmodule_injective hb)) with ⟨f, hfW, hf_ne⟩
        have hsw10 : Matrix.mulVec (zmod2Swap⁻¹).val ![1, 0] = ![0, 1] := by decide
        have hsw01 : Matrix.mulVec (zmod2Swap⁻¹).val ![0, 1] = ![1, 0] := by decide
        have hsw11 : Matrix.mulVec (zmod2Swap⁻¹).val ![1, 1] = ![1, 1] := by decide
        have hex_whitt : ∃ g : GL (Fin 2) (ZMod 2), steinbergWhittakerLinear
          (steinbergSubrep.toRepresentation g f) ≠ 0 := by
          by_contra hall
          have h_id := not_ne_iff.mp (not_exists.mp hall 1)
          rw [map_one, one_apply_eq_self] at h_id
          change (2 : ℚ)⁻¹ * (f.1 ![0, 1] - f.1 ![1, 1]) = 0 at h_id
          have h_sw := not_ne_iff.mp (not_exists.mp hall zmod2Swap)
          change (2 : ℚ)⁻¹ * (f.1 (Matrix.mulVec (zmod2Swap⁻¹).val ![0, 1]) - f.1 (Matrix.mulVec
            (zmod2Swap⁻¹).val ![1, 1])) = 0 at h_sw
          rw [hsw01, hsw11] at h_sw
          have hsum0 := f.2.2
          rw [sum_fin2_zmod2, f.2.1, zero_add] at hsum0
          have hf0 : f.1 ![0, 1] = 0 ∧ f.1 ![1, 1] = 0 := ⟨by linarith, by linarith⟩
          rw [steinberg_basis_decomp f, hf0.1, hf0.2] at hf_ne
          exact hf_ne (by simp)
        rcases hex_whitt with ⟨g₀, hg₀⟩
        let h : steinbergSubrep.toSubmodule := steinbergSubrep.toRepresentation g₀ f
        have hhW : h ∈ W.toSubmodule := W.apply_mem_toSubmodule g₀ hfW
        have hdiff_mem : h - steinbergSubrep.toRepresentation zmod2Shear.1 h ∈ W.toSubmodule :=
          W.toSubmodule.sub_mem hhW (W.apply_mem_toSubmodule zmod2Shear.1 hhW)
        have hdiff_eq : h - steinbergSubrep.toRepresentation zmod2Shear.1 h = (2 *
          steinbergWhittakerLinear h) • steinbergAltVec := by
          conv_lhs => rw [steinberg_basis_decomp h]
          rw [map_add, map_smul, map_smul, steinberg_shear_action.1, steinberg_shear_action.2,
            smul_neg, sub_add_eq_sub_sub, add_sub_cancel_left, sub_neg_eq_add, ← two_smul ℚ,
            smul_smul]
          rfl
        rw [hdiff_eq] at hdiff_mem
        have haltW : steinbergAltVec ∈ W.toSubmodule := by
          have hsm := W.toSubmodule.smul_mem (2 * steinbergWhittakerLinear h)⁻¹ hdiff_mem
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hg₀), one_smul] at hsm
        have ha := steinbergAlt_vals
        have hs := steinbergSym_vals
        have hsym_eq : steinbergSymVec = steinbergAltVec - (2 : ℚ) •
          steinbergSubrep.toRepresentation zmod2Swap steinbergAltVec := steinberg_eq_of_vals (by
            change _ = _ - 2 * steinbergAltVec.1 (Matrix.mulVec (zmod2Swap⁻¹).val ![1, 0])
            rw [hsw10, hs.1, ha.1, ha.2.1]
            norm_num) (by
            change _ = _ - 2 * steinbergAltVec.1 (Matrix.mulVec (zmod2Swap⁻¹).val ![0, 1])
            rw [hsw01, hs.2.1, ha.2.1, ha.1]
            norm_num) (by
            change _ = _ - 2 * steinbergAltVec.1 (Matrix.mulVec (zmod2Swap⁻¹).val ![1, 1])
            rw [hsw11, hs.2.2, ha.2.2]
            norm_num)
        have hsymW : steinbergSymVec ∈ W.toSubmodule := hsym_eq ▸ W.toSubmodule.sub_mem haltW
          (W.toSubmodule.smul_mem 2 (W.apply_mem_toSubmodule zmod2Swap haltW))
        refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun y _ ↦ ?_)
        rw [steinberg_basis_decomp y]
        exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ hsymW) (W.toSubmodule.smul_mem _
          haltW) }
/-- First closed `0`-binder ground producer for `RestrictedWhittakerFactor` over `Fin 2`. -/
def steinbergFactorTwoPlace : RestrictedWhittakerFactor ℚ (Fin 2) (fun _ ↦ GL (Fin 2) (ZMod 2)) (fun
    _ ↦ steinbergSubrep.toSubmodule) :=
  { ramifiedPlaces := {0}, unipotentSubgroup := fun _ ↦ upperUnipotentSubgroup (ZMod 2) 2,
    localChar := fun _ ↦ zmod2PsiChar, localRep := fun _ ↦ steinbergSubrep.toRepresentation,
    sphericalVec := fun i ↦ if i = 0 then (3 : ℚ) • steinbergAltVec + steinbergSymVec
      else steinbergAltVec + steinbergSymVec,
    normalizedFunctional := fun i ↦ if i = 0 then (2 : ℚ) • steinbergWhittakerLinear
      else steinbergWhittakerLinear }
/-- Second closed `0`-binder ground producer for `RestrictedWhittakerFactor` over `Fin 2`. -/
def steinbergFactorTwoRamified : RestrictedWhittakerFactor ℚ (Fin 2) (fun _ ↦ GL (Fin 2) (ZMod 2))
    (fun _ ↦ steinbergSubrep.toSubmodule) :=
  { ramifiedPlaces := {0, 1}, unipotentSubgroup := fun _ ↦ upperUnipotentSubgroup (ZMod 2) 2,
    localChar := fun _ ↦ zmod2PsiChar, localRep := fun _ ↦ steinbergSubrep.toRepresentation,
    sphericalVec := fun i ↦ if i = 0 then (2 : ℚ) • steinbergAltVec
      else (-3 : ℚ) • steinbergAltVec + steinbergSymVec,
    normalizedFunctional := fun i ↦ if i = 0 then (2 : ℚ) • steinbergWhittakerLinear
      else steinbergWhittakerLinear }
/-- Non-degeneracy instance on `RestrictedWhittakerFactor` over `Fin 2`. -/
scoped instance instNontrivialRestrictedFactor : Nontrivial (RestrictedWhittakerFactor ℚ (Fin 2)
    (fun _ ↦ GL (Fin 2) (ZMod 2)) (fun _ ↦ steinbergSubrep.toSubmodule)) :=
  ⟨steinbergFactorTwoPlace, steinbergFactorTwoRamified, fun h ↦ by
    have hr := congrArg RestrictedWhittakerFactor.ramifiedPlaces h
    dsimp [steinbergFactorTwoPlace, steinbergFactorTwoRamified] at hr
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    rw [← hr] at h1
    exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) h1⟩
private theorem steinberg_local_evals :
    steinbergWhittakerLinear (steinbergAltVec + steinbergSymVec) = 1 ∧
    ((2 : ℚ) • steinbergWhittakerLinear) ((3 : ℚ) • steinbergAltVec + steinbergSymVec) = 6 ∧
    ((2 : ℚ) • steinbergWhittakerLinear) ((2 : ℚ) • steinbergAltVec) = 4 ∧
    steinbergWhittakerLinear ((-3 : ℚ) • steinbergAltVec + steinbergSymVec) = -3 :=
  let hb := steinbergWhittakerLinear_basis
  ⟨by norm_num [map_add, hb.1, hb.2],
    by norm_num [LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, hb.1, hb.2],
    by norm_num [LinearMap.smul_apply, map_smul, smul_eq_mul, hb.1],
    by norm_num [map_add, map_smul, smul_eq_mul, hb.1, hb.2]⟩
/-- Closed `0`-binder admissibility and factorizability ground theorem on Steinberg factors. -/
theorem isEulerWhittakerAdmissible_steinberg : IsEulerWhittakerAdmissible steinbergFactorTwoPlace ∧
    IsEulerWhittakerAdmissible steinbergFactorTwoRamified ∧ IsRestrictedPureTensor
    steinbergFactorTwoPlace steinbergFactorTwoPlace.sphericalVec ∧ IsFactorizableWhittaker
    steinbergFactorTwoPlace (eulerWhittakerEval steinbergFactorTwoPlace Finset.univ) := by
  have hev := steinberg_local_evals
  have hfn : ∀ i : Fin 2, (if i = 0 then (2 : ℚ) • steinbergWhittakerLinear
      else steinbergWhittakerLinear) ∈ whittakerSubmodule (upperUnipotentSubgroup (ZMod 2) 2)
        zmod2PsiChar steinbergSubrep.toRepresentation :=
    Fin.forall_fin_two.mpr ⟨(whittakerSubmodule _ _ _).smul_mem 2
      isWhittakerFunctional_steinberg, isWhittakerFunctional_steinberg⟩
  have hadm2 : IsEulerWhittakerAdmissible steinbergFactorTwoPlace := ⟨hfn, Fin.forall_fin_two.mpr
    ⟨fun hi ↦ False.elim (hi (Finset.mem_singleton_self 0)), fun _ ↦ hev.1⟩, fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]
      exact hev.2.1.symm ▸ (by norm_num), fun _ ↦ hasLocalWhittakerMultOne_steinberg⟩
  have hadmR : IsEulerWhittakerAdmissible steinbergFactorTwoRamified := ⟨hfn, Fin.forall_fin_two.mpr
    ⟨fun hi ↦ False.elim (hi (by decide)), fun hi ↦ False.elim (hi (by decide))⟩,
    Fin.forall_fin_two.mpr ⟨fun _ ↦ hev.2.2.1.symm ▸ (by norm_num),
      fun _ ↦ hev.2.2.2.symm ▸ (by norm_num)⟩, fun _ ↦ hasLocalWhittakerMultOne_steinberg⟩
  refine ⟨hadm2, hadmR, isRestrictedPureTensor_spherical steinbergFactorTwoPlace, fun ξ _ i ↦ ?_⟩
  let c : ℚ := ∏ j ∈ (Finset.univ : Finset (Fin 2)).erase i,
    steinbergFactorTwoPlace.normalizedFunctional j (ξ j)
  refine ⟨c • steinbergFactorTwoPlace.normalizedFunctional i, (whittakerSubmodule _ _ _).smul_mem c
    (hadm2.1 i), fun w ↦ ?_⟩
  unfold eulerWhittakerEval
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
/-- Explicit Euler product evaluations (`6` and `-12`) on the two Steinberg ground factors. -/
theorem eulerWhittakerEval_steinberg_eq : eulerWhittakerEval steinbergFactorTwoPlace Finset.univ
    steinbergFactorTwoPlace.sphericalVec = 6 ∧ eulerWhittakerEval steinbergFactorTwoRamified
    Finset.univ steinbergFactorTwoRamified.sphericalVec = -12 :=
  ⟨(Fin.prod_univ_two _).trans ((congrArg₂ HMul.hMul steinberg_local_evals.2.1
    steinberg_local_evals.1).trans (by norm_num)), (Fin.prod_univ_two _).trans ((congrArg₂ HMul.hMul
    steinberg_local_evals.2.2.1 steinberg_local_evals.2.2.2).trans (by norm_num))⟩
/-- First closed `0`-binder ground producer for `CuspidalWhittakerEmbedding`. -/
def steinbergWhittakerEmbedding : CuspidalWhittakerEmbedding ℚ (GL (Fin 2) (ZMod 2))
    steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod 2) 2)
    zmod2PsiChar) :=
  { cuspRep := steinbergSubrep.toRepresentation,
    whittakerRep := whittakerRightRep ℚ (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar,
    whittakerTransform := frobeniusWhittakerEquiv _ _ _ ⟨steinbergWhittakerLinear,
      isWhittakerFunctional_steinberg⟩,
    evalAtOne := whittakerEvalOne ℚ (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar,
    unipotentSub := upperUnipotentSubgroup (ZMod 2) 2, psiChar := zmod2PsiChar }
/-- Second closed `0`-binder ground producer for `CuspidalWhittakerEmbedding`. -/
def scaledSteinbergEmbedding : CuspidalWhittakerEmbedding ℚ (GL (Fin 2) (ZMod 2))
    steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod 2) 2)
    zmod2PsiChar) :=
  { cuspRep := steinbergSubrep.toRepresentation,
    whittakerRep := whittakerRightRep ℚ (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar,
    whittakerTransform := frobeniusWhittakerEquiv _ _ _ ((3 : ℚ) • ⟨steinbergWhittakerLinear,
      isWhittakerFunctional_steinberg⟩),
    evalAtOne := (2 : ℚ) • whittakerEvalOne ℚ (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar,
    unipotentSub := upperUnipotentSubgroup (ZMod 2) 2, psiChar := zmod2PsiChar }
/-- Closed `0`-binder ground theorem proving `IsCuspidalWhittakerUnfolding` on both producers. -/
theorem isCuspidalWhittakerUnfolding_steinberg : IsCuspidalWhittakerUnfolding
    steinbergWhittakerEmbedding ∧ IsCuspidalWhittakerUnfolding scaledSteinbergEmbedding := by
  have hirr : Representation.IsIrreducible steinbergSubrep.toRepresentation :=
    isIrreducible_steinberg
  let wElem : whittakerSubmodule (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar
    steinbergSubrep.toRepresentation := ⟨steinbergWhittakerLinear, isWhittakerFunctional_steinberg⟩
  have hne1 : wElem ≠ 0 := fun hz ↦ zero_ne_one ((congrArg (fun x : whittakerSubmodule _ _ _ ↦ x.1
    steinbergAltVec) hz).symm.trans steinbergWhittakerLinear_basis.1)
  refine ⟨⟨frobeniusWhittaker_injective_of_isIrreducible wElem hne1, fun W hW ↦ Subtype.ext (funext
    fun g ↦ (congrArg W.1 (one_mul g)).symm.trans (hW g)), fun u W ↦ ?_⟩,
    ⟨frobeniusWhittaker_injective_of_isIrreducible _ (smul_ne_zero (by norm_num) hne1), fun W hW ↦
    Subtype.ext (funext fun g ↦ ?_), fun u W ↦ ?_⟩⟩
  · exact (congrArg W.1 (one_mul u.1)).trans ((congrArg W.1 (mul_one u.1).symm).trans (W.2 u 1))
  · have hg : (2 : ℚ) * W.1 (1 * g) = 0 := hW g
    rw [one_mul] at hg
    exact mul_left_cancel₀ two_ne_zero (hg.trans (mul_zero 2).symm)
  · change (2 : ℚ) * W.1 (1 * u.1) = (zmod2PsiChar u : ℚ) * ((2 : ℚ) * W.1 1)
    rw [one_mul, ← mul_one u.1, W.2 u 1]
    ring
/-- Explicit identity evaluations (`1` and `6`) on the two `CuspidalWhittakerEmbedding` terms. -/
theorem steinbergWhittakerEmbedding_eval : steinbergWhittakerEmbedding.evalAtOne
  (steinbergWhittakerEmbedding.whittakerTransform steinbergAltVec) = 1 ∧
  scaledSteinbergEmbedding.evalAtOne (scaledSteinbergEmbedding.whittakerTransform steinbergAltVec) =
  6 := ⟨by
  change steinbergWhittakerLinear (steinbergSubrep.toRepresentation 1 steinbergAltVec) = 1
  rw [map_one, one_apply_eq_self, steinbergWhittakerLinear_basis.1], by
  change (2 : ℚ) * ((3 : ℚ) * steinbergWhittakerLinear (steinbergSubrep.toRepresentation 1
    steinbergAltVec)) = 6
  norm_num [map_one, one_apply_eq_self, steinbergWhittakerLinear_basis.1]⟩
/-- Non-degeneracy instance on `CuspidalWhittakerEmbedding`. -/
scoped instance instNontrivialCuspidalEmbedding : Nontrivial (CuspidalWhittakerEmbedding ℚ (GL (Fin
  2) (ZMod 2)) steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod
  2) 2) zmod2PsiChar)) := ⟨steinbergWhittakerEmbedding, scaledSteinbergEmbedding, fun h ↦ by
    have hev := congrArg (fun E ↦ E.evalAtOne (E.whittakerTransform steinbergAltVec)) h
    rw [steinbergWhittakerEmbedding_eval.1, steinbergWhittakerEmbedding_eval.2] at hev
    norm_num at hev⟩
/-- Coordinate permutation representation of `Equiv.Perm (Fin 3)` on `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def complexCoordPermRep : Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin
    3)) :=
  { toFun := fun σ ↦
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x.ofLp (σ⁻¹ i),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    map_one' := LinearMap.ext fun _ ↦ rfl,
    map_mul' := fun σ τ ↦ LinearMap.ext fun _ ↦ by
      rw [mul_inv_rev]
      rfl }
/-- `complexCoordPermRep` preserves the complex Euclidean inner product. -/
theorem isUnitaryRep_complexCoordPerm : IsUnitaryRep complexCoordPermRep := fun σ x y ↦ by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp (σ⁻¹) fun i ↦ inner ℂ (x.ofLp i) (y.ofLp i)
/-- Diagonal element constructor in `GL_n(ℚ)` from a tuple of rational units. -/
def diagRatGL {n : ℕ} (d : Fin n → ℚˣ) : GL (Fin n) ℚ :=
  { val := Matrix.diagonal fun i ↦ (d i : ℚ), inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : ℚˣ),
    val_inv := (Matrix.diagonal_mul_diagonal _ _).trans (by simp),
    inv_val := (Matrix.diagonal_mul_diagonal _ _).trans (by simp) }
/-- First closed `0`-binder ground producer for `SatakeCuspidalHom` (rank `2`, `Fin 2` places). -/
noncomputable def rankTwoSatakeHom : SatakeCuspidalHom ℚ (Fin 2) 2 (GL (Fin 2) (ZMod 2))
    steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod 2) 2)
    zmod2PsiChar) :=
  { unfolding := steinbergWhittakerEmbedding, ramifiedSet := {0}, residueCard := ![2, 3],
    satakeClass := fun W i ↦ by
      classical
      exact if W = ⊥ then diagRatGL ![1, Units.mk0 2 (by norm_num)] else if i = 0 then diagRatGL
        ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)] else diagRatGL ![Units.mk0 3 (by
        norm_num), Units.mk0 5 (by norm_num)] }
/-- Second closed `0`-binder ground producer for `SatakeCuspidalHom` (rank `3`, `Fin 3` places). -/
noncomputable def rankThreeSatakeHom : SatakeCuspidalHom ℚ (Fin 3) 3 (GL (Fin 2) (ZMod 2))
    steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod 2) 2)
    zmod2PsiChar) :=
  { unfolding := scaledSteinbergEmbedding, ramifiedSet := {0, 2}, residueCard := ![2, 5, 7],
    satakeClass := fun W i ↦ by
      classical
      exact if W = ⊥ then diagRatGL ![1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)] else
        if i = 1 then diagRatGL ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 5
        (by norm_num)] else diagRatGL ![Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num),
        Units.mk0 7 (by norm_num)] }
/-- Non-degeneracy instance on `SatakeCuspidalHom`. -/
scoped instance instNontrivialSatakeHom : Nontrivial (SatakeCuspidalHom ℚ (Fin 2) 2 (GL (Fin 2)
    (ZMod 2)) steinbergSubrep.toSubmodule (whittakerFuncSubmodule ℚ (upperUnipotentSubgroup (ZMod 2)
    2) zmod2PsiChar)) :=
  ⟨rankTwoSatakeHom, { rankTwoSatakeHom with residueCard := ![3, 5] }, fun h ↦ by
    have hr := congrArg (fun S ↦ S.residueCard 0) h
    dsimp [rankTwoSatakeHom] at hr
    omega⟩
/-- Closed `0`-binder ground theorem for `HasOutsideSSatakeAgreement` and `IsRankinSelbergRigid`. -/
theorem isRankinSelbergRigid_ground : HasOutsideSSatakeAgreement rankTwoSatakeHom {0} ⊤ ⊤ ∧
    IsRankinSelbergRigid rankTwoSatakeHom {⊤} ∧ IsRankinSelbergRigid rankThreeSatakeHom {⊤} := by
  have hunf := isCuspidalWhittakerUnfolding_steinberg
  have hmultW : ∀ W : Subrepresentation steinbergWhittakerEmbedding.cuspRep, W = ⊤ →
      HasLocalWhittakerMultOne (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar
        W.toRepresentation := fun W hW Λ₁ hΛ₁ Λ₂ hΛ₂ hne ↦ by
    have hmem : ∀ v : steinbergSubrep.toSubmodule, v ∈ W.toSubmodule := fun v ↦ hW ▸ trivial
    let liftMap : (W.toSubmodule →ₗ[ℚ] ℚ) → (steinbergSubrep.toSubmodule →ₗ[ℚ] ℚ) := fun Λ ↦
      { toFun := fun v ↦ Λ ⟨v, hmem v⟩, map_add' := fun x y ↦ map_add Λ ⟨x, hmem x⟩ ⟨y, hmem y⟩,
        map_smul' := fun c x ↦ map_smul Λ c ⟨x, hmem x⟩ }
    have hL₁_ne : liftMap Λ₁ ≠ 0 := fun hz ↦ hne (LinearMap.ext fun ⟨v, _⟩ ↦ congrArg (fun f : _
      →ₗ[ℚ] ℚ ↦ f v) hz)
    rcases hasLocalWhittakerMultOne_steinberg (liftMap Λ₁) (fun u v ↦ hΛ₁ u ⟨v, hmem v⟩) (liftMap
      Λ₂) (fun u v ↦ hΛ₂ u ⟨v, hmem v⟩) hL₁_ne with ⟨c, hc⟩
    exact ⟨c, LinearMap.ext fun ⟨v, _⟩ ↦ congrArg (fun f : _ →ₗ[ℚ] ℚ ↦ f v) hc⟩
  refine ⟨⟨Finset.Subset.refl _, Fin.forall_fin_two.mpr ⟨fun hv ↦ False.elim (hv
    (Finset.mem_singleton_self 0)), fun _ ↦ by decide⟩, fun _ _ _ _ ↦ rfl⟩, ⟨hunf.1, fun W hW ↦
    hmultW W (Set.mem_singleton_iff.mp hW), fun W₁ h₁ W₂ h₂ _ _ ↦ ?_⟩, ⟨hunf.2, fun W hW ↦ hmultW W
    (Set.mem_singleton_iff.mp hW), fun W₁ h₁ W₂ h₂ _ _ ↦ ?_⟩⟩
  · exact Set.mem_singleton_iff.mp h₁ ▸ Set.mem_singleton_iff.mp h₂ ▸ ⟨Representation.Equiv.refl _⟩
  · exact Set.mem_singleton_iff.mp h₁ ▸ Set.mem_singleton_iff.mp h₂ ▸ ⟨Representation.Equiv.refl _⟩
/-- Explicit evaluation of Euler determinants, Satake traces, and residue cardinalities. -/
theorem satakeCuspidalHom_trace_eval : localInvEulerDet (diagRatGL ![Units.mk0 2 (by norm_num),
    Units.mk0 3 (by norm_num)]) 1 * diagRankinSelbergFactor (diagRatGL ![Units.mk0 2 (by norm_num),
    Units.mk0 3 (by norm_num)]) (diagRatGL ![1, 1]) 1 = 8 ∧ Matrix.trace
    (rankTwoSatakeHom.satakeClass ⊤ 1).val = 8 ∧ rankTwoSatakeHom.residueCard 1 = 3 ∧
    rankThreeSatakeHom.residueCard 2 = 7 := by
  classical
  have hcl : rankTwoSatakeHom.satakeClass ⊤ 1 = diagRatGL ![Units.mk0 3 (by norm_num), Units.mk0 5
    (by norm_num)] := by
    change (if (⊤ : Subrepresentation steinbergSubrep.toRepresentation) = ⊥ then _ else if (1 : Fin
      2) = 0 then _ else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (steinberg_top_ne_bot h), ite_eq_right_iff.mpr fun h
      ↦ False.elim ((by decide : (1 : Fin 2) ≠ 0) h)]
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold localInvEulerDet diagRankinSelbergFactor
    rw [Matrix.det_fin_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [diagRatGL]
  · rw [hcl, Matrix.trace_fin_two]
    norm_num [diagRatGL]
/-- Shear-invariant linear functional `(2 : ℚ)⁻¹ * (f(0, 1) + f(1, 1))` on `steinbergSubrep`. -/
def steinbergEvenLinear : steinbergSubrep.toSubmodule →ₗ[ℚ] ℚ :=
  { toFun := fun f ↦ (2 : ℚ)⁻¹ * (f.1 ![0, 1] + f.1 ![1, 1]),
    map_add' := fun f₁ f₂ ↦ by
      change (2 : ℚ)⁻¹ * ((f₁.1 ![0, 1] + f₂.1 ![0, 1]) + (f₁.1 ![1, 1] + f₂.1 ![1, 1])) = _
      ring,
    map_smul' := fun c f ↦ by
      change (2 : ℚ)⁻¹ * (c * f.1 ![0, 1] + c * f.1 ![1, 1]) = c * (_ * _)
      ring }
/-- Evaluation of `steinbergEvenLinear` on `steinbergSymVec` (`= 1`) and `steinbergAltVec`. -/
theorem steinbergEvenLinear_basis : steinbergEvenLinear steinbergSymVec = 1 ∧ steinbergEvenLinear
    steinbergAltVec = 0 := ⟨by
  change (2 : ℚ)⁻¹ * (steinbergSymVec.1 ![0, 1] + steinbergSymVec.1 ![1, 1]) = 1
  norm_num [steinbergSym_vals.2.1, steinbergSym_vals.2.2], by
  change (2 : ℚ)⁻¹ * (steinbergAltVec.1 ![0, 1] + steinbergAltVec.1 ![1, 1]) = 0
  norm_num [steinbergAlt_vals.2.1, steinbergAlt_vals.2.2]⟩
/-- Odd Frobenius-reciprocity embedding of `steinbergSubrep` into `whittakerRightRep ℚ ⊥ 1`. -/
def steinbergOddEmbed : steinbergSubrep.toRepresentation.IntertwiningMap (whittakerRightRep ℚ (⊥ :
    Subgroup (GL (Fin 2) (ZMod 2))) 1) :=
  frobeniusWhittakerEquiv ⊥ 1 steinbergSubrep.toRepresentation ⟨steinbergWhittakerLinear,
    fun u v ↦ by
      rw [Subgroup.mem_bot.mp u.2, map_one, one_apply_eq_self, MonoidHom.one_apply, Units.val_one,
        one_mul]⟩
/-- Even Frobenius-reciprocity embedding of `steinbergSubrep` into `whittakerRightRep ℚ ⊥ 1`. -/
def steinbergEvenEmbed : steinbergSubrep.toRepresentation.IntertwiningMap (whittakerRightRep ℚ (⊥ :
    Subgroup (GL (Fin 2) (ZMod 2))) 1) :=
  frobeniusWhittakerEquiv ⊥ 1 steinbergSubrep.toRepresentation ⟨steinbergEvenLinear, fun u v ↦ by
    rw [Subgroup.mem_bot.mp u.2, map_one, one_apply_eq_self, MonoidHom.one_apply, Units.val_one,
      one_mul]⟩
/-- Identity-element evaluations of `steinbergOddEmbed` and `steinbergEvenEmbed`. -/
theorem steinbergOddEvenEmbed_eval : (steinbergOddEmbed steinbergAltVec).1 1 = 1 ∧
    (steinbergEvenEmbed steinbergSymVec).1 1 = 1 := ⟨by
  change steinbergWhittakerLinear (steinbergSubrep.toRepresentation 1 steinbergAltVec) = 1
  rw [map_one, one_apply_eq_self, steinbergWhittakerLinear_basis.1], by
  change steinbergEvenLinear (steinbergSubrep.toRepresentation 1 steinbergSymVec) = 1
  rw [map_one, one_apply_eq_self, steinbergEvenLinear_basis.1]⟩
/-- **Sharpness 1**: failure of `HasLocalWhittakerMultOne` yields multiplicity `2`. -/
theorem sharpness_whittakerMultOne_indispensable : Function.Injective steinbergOddEmbed ∧ ¬
    HasLocalWhittakerMultOne (⊥ : Subgroup (GL (Fin 2) (ZMod 2))) 1 steinbergSubrep.toRepresentation
    ∧ (∀ c : ℚ, steinbergEvenEmbed ≠ c • steinbergOddEmbed) ∧ steinbergOddEmbed.range.toSubmodule ≠
    steinbergEvenEmbed.range.toSubmodule := by
  have hirr : Representation.IsIrreducible steinbergSubrep.toRepresentation :=
    isIrreducible_steinberg
  have hcov : ∀ L : steinbergSubrep.toSubmodule →ₗ[ℚ] ℚ, L ∈ whittakerSubmodule
      (⊥ : Subgroup (GL (Fin 2) (ZMod 2))) 1 steinbergSubrep.toRepresentation := fun L u v ↦ by
    rw [Subgroup.mem_bot.mp u.2, map_one, one_apply_eq_self, MonoidHom.one_apply, Units.val_one,
      one_mul]
  have hw1 := hcov steinbergWhittakerLinear
  have hw2 := hcov steinbergEvenLinear
  have hne : (⟨steinbergWhittakerLinear, hw1⟩ : whittakerSubmodule _ _ _) ≠ 0 := fun hz ↦
    zero_ne_one ((congrArg (fun x : whittakerSubmodule _ _ _ ↦ x.1 steinbergAltVec) hz).symm.trans
      steinbergWhittakerLinear_basis.1)
  refine ⟨frobeniusWhittaker_injective_of_isIrreducible _ hne, fun hmult ↦ ?_, fun c hceq ↦ ?_,
    fun hrng ↦ ?_⟩
  · rcases hmult steinbergWhittakerLinear hw1 steinbergEvenLinear hw2
      (fun hz ↦ hne (Subtype.ext hz)) with ⟨c, hc⟩
    have hs := congrArg (fun L : _ →ₗ[ℚ] ℚ ↦ L steinbergSymVec) hc
    rw [steinbergEvenLinear_basis.1, LinearMap.smul_apply, smul_eq_mul,
      steinbergWhittakerLinear_basis.2, mul_zero] at hs
    exact one_ne_zero hs
  · have hev := congrArg (fun T : steinbergSubrep.toRepresentation.IntertwiningMap _ ↦
      (T steinbergSymVec).1 1) hceq
    rw [steinbergOddEvenEmbed_eval.2] at hev
    change (1 : ℚ) = c * steinbergWhittakerLinear (steinbergSubrep.toRepresentation 1
      steinbergSymVec) at hev
    rw [map_one, one_apply_eq_self, steinbergWhittakerLinear_basis.2, mul_zero] at hev
    exact one_ne_zero hev
  · have hmem : steinbergOddEmbed steinbergAltVec ∈ steinbergOddEmbed.range.toSubmodule :=
      ⟨steinbergAltVec, rfl⟩
    rw [hrng] at hmem
    rcases hmem with ⟨f, hf⟩
    have hev1 : (steinbergEvenEmbed f).1 1 = 1 :=
      (congrArg (fun W : whittakerFuncSubmodule _ _ _ ↦ W.1 1) hf).trans
        steinbergOddEvenEmbed_eval.1
    have hevu : (steinbergEvenEmbed f).1 zmod2Shear.1 = -1 :=
      (congrArg (fun W : whittakerFuncSubmodule _ _ _ ↦ W.1 zmod2Shear.1) hf).trans (by
        change steinbergWhittakerLinear (steinbergSubrep.toRepresentation zmod2Shear.1
          steinbergAltVec) = -1
        rw [steinberg_shear_action.2, map_neg, steinbergWhittakerLinear_basis.1])
    have hfix : (steinbergEvenEmbed f).1 zmod2Shear.1 = (steinbergEvenEmbed f).1 1 := by
      change (2 : ℚ)⁻¹ * (f.1 (Matrix.mulVec (zmod2Shear.1⁻¹).val ![0, 1]) + f.1 (Matrix.mulVec
        (zmod2Shear.1⁻¹).val ![1, 1])) = (2 : ℚ)⁻¹ * (f.1 (Matrix.mulVec 1 ![0, 1]) + f.1
        (Matrix.mulVec 1 ![1, 1]))
      rw [Matrix.one_mulVec, Matrix.one_mulVec, (by decide : Matrix.mulVec (zmod2Shear.1⁻¹).val
        ![0, 1] = ![1, 1]), (by decide : Matrix.mulVec (zmod2Shear.1⁻¹).val ![1, 1] = ![0, 1])]
      ring
    linarith
/-- First-factor inclusion `f ↦ (f, 0)` of `steinbergSubrep` into `St_2 × St_2`. -/
noncomputable def steinbergLeftInl : steinbergSubrep.toRepresentation.IntertwiningMap
    (steinbergSubrep.toRepresentation.prod steinbergSubrep.toRepresentation) :=
  Representation.IntertwiningMap.inl ℚ _ _
/-- Diagonal inclusion `f ↦ (f, f)` of `steinbergSubrep` into `St_2 × St_2`. -/
noncomputable def steinbergDiagInl : steinbergSubrep.toRepresentation.IntertwiningMap
    (steinbergSubrep.toRepresentation.prod steinbergSubrep.toRepresentation) :=
  (Representation.IntertwiningMap.id _).prod (Representation.IntertwiningMap.id _)
/-- Degenerate Whittaker operator on `St_2 × St_2` with nontrivial kernel `{0} × St_2`. -/
noncomputable def reducibleKernelTransform : (steinbergSubrep.toRepresentation.prod
    steinbergSubrep.toRepresentation).IntertwiningMap (whittakerRightRep ℚ (upperUnipotentSubgroup
    (ZMod 2) 2) zmod2PsiChar) :=
  steinbergWhittakerEmbedding.whittakerTransform.comp (Representation.IntertwiningMap.fst ℚ _ _)
/-- Evaluation of `reducibleKernelTransform` on `steinbergLeftInl` and `steinbergDiagInl`. -/
theorem reducibleKernelTransform_eval : whittakerEvalOne ℚ (upperUnipotentSubgroup (ZMod 2) 2)
    zmod2PsiChar (reducibleKernelTransform (steinbergLeftInl steinbergAltVec)) = 1 ∧
    whittakerEvalOne ℚ (upperUnipotentSubgroup (ZMod 2) 2) zmod2PsiChar (reducibleKernelTransform
    (steinbergDiagInl steinbergAltVec)) = 1 ∧ reducibleKernelTransform (0, steinbergAltVec) = 0 :=
  ⟨by exact steinbergWhittakerEmbedding_eval.1, by exact steinbergWhittakerEmbedding_eval.1,
    map_zero steinbergWhittakerEmbedding.whittakerTransform⟩
/-- **Sharpness Counterexample 2**: dropping Whittaker injectivity breaks multiplicity one. -/
theorem sharpness_cuspidalInjectivity_indispensable : ¬ Function.Injective reducibleKernelTransform
    ∧ reducibleKernelTransform.comp steinbergLeftInl = reducibleKernelTransform.comp
    steinbergDiagInl ∧ (∀ c : ℚ, steinbergDiagInl ≠ c • steinbergLeftInl) ∧
    steinbergLeftInl.range.toSubmodule ≠ steinbergDiagInl.range.toSubmodule := by
  have halt_ne : steinbergAltVec ≠ 0 := fun hz ↦ one_ne_zero
    (steinbergWhittakerLinear_basis.1.symm.trans ((congrArg steinbergWhittakerLinear hz).trans
    (map_zero _)))
  refine ⟨fun hinj ↦ halt_ne (congrArg Prod.snd (hinj (reducibleKernelTransform_eval.2.2.trans
    (map_zero _).symm))), Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl), fun c hceq
    ↦ ?_, fun hrng ↦ ?_⟩
  · have hev := congrArg (fun T : steinbergSubrep.toRepresentation.IntertwiningMap _ ↦ (T
      steinbergAltVec).2) hceq
    change steinbergAltVec = c • (0 : steinbergSubrep.toSubmodule) at hev
    rw [smul_zero] at hev
    exact halt_ne hev
  · have hmem : (steinbergAltVec, (0 : steinbergSubrep.toSubmodule)) ∈
      steinbergLeftInl.range.toSubmodule := ⟨steinbergAltVec, rfl⟩
    rw [hrng] at hmem
    rcases hmem with ⟨g, hg⟩
    exact halt_ne ((congrArg Prod.fst hg).symm.trans (congrArg Prod.snd hg))
end GroundAndSharpness
end NumberTheory.Automorphic.CuspidalMultOne
