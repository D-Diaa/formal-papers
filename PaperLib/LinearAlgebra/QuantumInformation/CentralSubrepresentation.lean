module

public import PaperLib.LinearAlgebra.QuantumInformation.CommutingTorsionUnitary

/-!
# Right-Regular Unitary Representations and Central Separating Subrepresentations

This module constructs the right-translation endomorphisms `rightRegOp` on `EuclideanSpace ℂ K`
(`WithLp 2 (K → ℂ)`), bundles the faithful right-regular unitary representation
$K \to_* \mathrm{U}(\ell^2(K, \mathbb{C}))$ of a finite group $K$, restricts it to the invariant
$\zeta$-eigenspace (isotypic subspace) $W_\zeta(J) = \ker(R_J - \zeta \cdot 1)$ of a central
element $J \in Z(K)$, and applies discrete Fourier spectral projection from
`PaperLib.LinearAlgebra.QuantumInformation.CommutingTorsionUnitary` to show that every
non-identity central element $J \ne 1$ of a finite group $K$ acts as a nontrivial unit-modulus
scalar $\zeta \cdot 1$ on a nontrivial finite-dimensional complex inner product space.

## Main declarations

- `QuantumInformation.rightRegOp`, `QuantumInformation.rightRegOp_injective`,
  `QuantumInformation.rightRegUnitaryHom`, `QuantumInformation.rightRegUnitaryHom_injective`:
  right-translation linear operators on `EuclideanSpace ℂ K` and the faithful right-regular unitary
  representation $K \to_* \mathrm{U}(\ell^2(K, \mathbb{C}))$ of a finite group $K$.
- `QuantumInformation.centralIsotypicSpace`, `QuantumInformation.centralIsotypicOp`,
  `QuantumInformation.centralIsotypicUnitaryHom`,
  `QuantumInformation.centralIsotypicUnitaryHom_apply_central`: invariant $\zeta$-eigenspace
  $W_\zeta(J) \le \ell^2(K, \mathbb{C})$ of a central element $J \in Z(K)$ and its restricted
  unitary subrepresentation sending $J$ to $\zeta \cdot 1$.
- `QuantumInformation.stdPrimitiveRoot_orderOf_ne_one`,
  `QuantumInformation.nontrivial_centralIsotypicSpace_stdPrimitiveRoot`,
  `QuantumInformation.one_le_finrank_centralIsotypicSpace_stdPrimitiveRoot`,
  `QuantumInformation.exists_centralSeparatingUnitaryRep`: non-identity and eigenspace
  nontriviality ($\dim_{\mathbb{C}} W_{\zeta_J}(J) \ge 1$) at
  $\zeta_J = \exp(2\pi i / \mathrm{orderOf}(J))$ for $J \ne 1$, together with universe-polymorphic
  existential packaging of a central-separating finite-dimensional unitary representation and
  concrete non-vacuity witnesses on `Multiplicative (ZMod 2)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace QuantumInformation

section RightRegularUnitaryRep

/-- Right-translation $\mathbb{C}$-linear operator `(rightRegOp g ψ)(x) = ψ(x * g)` induced by an
element $g \in K$ of a type $K$ with multiplication on `EuclideanSpace ℂ K`
(`WithLp 2 (K → ℂ)`). -/
noncomputable def rightRegOp {K : Type*} [Mul K] (g : K) :
    EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x * g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `rightRegOp` applied to a vector in `EuclideanSpace ℂ K`. -/
lemma rightRegOp_def {K : Type*} [Mul K] (g : K) (ψ : EuclideanSpace ℂ K) :
    rightRegOp g ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (x * g)) :=
  rfl

/-- Coordinatewise evaluation of `rightRegOp g ψ` at $x \in K$. -/
@[simp, grind =]
lemma rightRegOp_apply_ofLp {K : Type*} [Mul K] (g : K) (ψ : EuclideanSpace ℂ K) (x : K) :
    (rightRegOp g ψ).ofLp x = ψ.ofLp (x * g) :=
  rfl

/-- At the multiplicative identity $1 \in K$ of a monoid $K$, `rightRegOp 1` is the identity
endomorphism $1$. -/
@[simp, grind =]
lemma rightRegOp_one {K : Type*} [Monoid K] :
    rightRegOp (1 : K) = 1 := by
  ext ψ x
  rw [rightRegOp_apply_ofLp, one_apply_eq_self, mul_one]

/-- Right-translation respects multiplication: `rightRegOp (a * b) = rightRegOp a * rightRegOp b`
for any semigroup $K$. -/
lemma rightRegOp_mul {K : Type*} [Semigroup K] (a b : K) :
    rightRegOp (a * b) = rightRegOp a * rightRegOp b := by
  ext ψ x
  rw [rightRegOp_apply_ofLp, mul_apply_eq_comp, rightRegOp_apply_ofLp, rightRegOp_apply_ofLp,
    mul_assoc]

/-- Right-translation respects natural powers: `rightRegOp (g ^ n) = rightRegOp g ^ n` for any
monoid $K$. -/
lemma rightRegOp_pow {K : Type*} [Monoid K] (g : K) (n : ℕ) :
    rightRegOp (g ^ n) = rightRegOp g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, rightRegOp_mul, ih, pow_succ]

/-- Faithfulness of the right-regular linear action `rightRegOp` for an arbitrary group $K$. -/
theorem rightRegOp_injective {K : Type*} [Group K] :
    Function.Injective (rightRegOp (K := K)) := by
  classical
  intro g h hgh
  let δ₁ : EuclideanSpace ℂ K := EuclideanSpace.single (1 : K) (1 : ℂ)
  have heval := congr_arg (fun T : EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K ↦
    (T δ₁).ofLp g⁻¹) hgh
  simp only [rightRegOp_apply_ofLp, inv_mul_cancel] at heval
  have h1 : δ₁.ofLp 1 = 1 := by simp [δ₁]
  rw [h1] at heval
  by_contra hne
  have hg_ne : g⁻¹ * h ≠ 1 := fun hmul ↦ hne (inv_mul_eq_one.mp hmul)
  have h0 : δ₁.ofLp (g⁻¹ * h) = 0 := by simp [δ₁, hg_ne]
  rw [h0] at heval
  exact one_ne_zero heval

/-- On a finite group $K$, the Hilbert-space adjoint `star (rightRegOp g)` on
$\ell^2(K, \mathbb{C})$ equals `rightRegOp g⁻¹`. -/
lemma star_rightRegOp {K : Type*} [Group K] [Fintype K] (g : K) :
    star (rightRegOp g) = rightRegOp g⁻¹ := by
  apply LinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, rightRegOp_apply_ofLp]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x ↦ by simp

/-- Every right-regular operator `rightRegOp g` of a finite group $K$ belongs to the unitary
submonoid `unitary (EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K)`. -/
lemma rightRegOp_mem_unitary {K : Type*} [Group K] [Fintype K] (g : K) :
    rightRegOp g ∈ unitary (EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K) := by
  rw [Unitary.mem_iff, star_rightRegOp, ← rightRegOp_mul, ← rightRegOp_mul,
    inv_mul_cancel, mul_inv_cancel, rightRegOp_one]
  exact ⟨rfl, rfl⟩

/-- Right-regular unitary representation $K \to_* \mathrm{U}(\ell^2(K, \mathbb{C}))$ of a finite
group $K$. -/
noncomputable def rightRegUnitaryHom (K : Type*) [Group K] [Fintype K] :
    K →* unitary (EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K) where
  toFun g := ⟨rightRegOp g, rightRegOp_mem_unitary g⟩
  map_one' := Subtype.ext rightRegOp_one
  map_mul' a b := Subtype.ext (rightRegOp_mul a b)

/-- Unfolding identity for `rightRegUnitaryHom` at $g \in K$. -/
lemma rightRegUnitaryHom_def {K : Type*} [Group K] [Fintype K] (g : K) :
    rightRegUnitaryHom K g = ⟨rightRegOp g, rightRegOp_mem_unitary g⟩ :=
  rfl

/-- Underlying linear operator of `rightRegUnitaryHom K g` on $\ell^2(K, \mathbb{C})$. -/
@[simp, grind =]
lemma rightRegUnitaryHom_apply_coe {K : Type*} [Group K] [Fintype K] (g : K) :
    ((rightRegUnitaryHom K g :
      unitary (EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K)) :
      EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K) = rightRegOp g :=
  rfl

/-- **Faithfulness of the Right-Regular Unitary Representation**: for every finite group $K$,
`rightRegUnitaryHom K` is injective. -/
theorem rightRegUnitaryHom_injective (K : Type*) [Group K] [Fintype K] :
    Function.Injective (rightRegUnitaryHom K) :=
  fun _ _ hgh ↦ rightRegOp_injective (congr_arg Subtype.val hgh)

end RightRegularUnitaryRep

section CentralIsotypicSubrepresentation

/-- The $\zeta$-eigenspace (isotypic subspace)
$W_\zeta(J) = \{ \psi \mid R_J \psi = \zeta \psi \}$ of the right-translation operator
`rightRegOp J` associated with $J \in K$ and $\zeta \in \mathbb{C}$. -/
noncomputable def centralIsotypicSpace {K : Type*} [Mul K] (J : K) (ζ : ℂ) :
    Submodule ℂ (EuclideanSpace ℂ K) :=
  LinearMap.ker (rightRegOp J - ζ • 1)

/-- Unfolding identity for `centralIsotypicSpace` as the kernel of `rightRegOp J - ζ • 1`. -/
lemma centralIsotypicSpace_def {K : Type*} [Mul K] (J : K) (ζ : ℂ) :
    centralIsotypicSpace J ζ = LinearMap.ker (rightRegOp J - ζ • 1) :=
  rfl

/-- Membership in `centralIsotypicSpace J ζ` holds if and only if `rightRegOp J ψ = ζ • ψ`. -/
@[simp, grind =]
lemma mem_centralIsotypicSpace_iff {K : Type*} [Mul K] (J : K) (ζ : ℂ)
    (ψ : EuclideanSpace ℂ K) :
    ψ ∈ centralIsotypicSpace J ζ ↔ rightRegOp J ψ = ζ • ψ := by
  rw [centralIsotypicSpace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero]

/-- Invariance of `centralIsotypicSpace J ζ` under `rightRegOp g` for every $g \in K$ when
$J \in Z(K)$ lies in the center of the group $K$. -/
lemma rightRegOp_mem_centralIsotypicSpace {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) {ψ : EuclideanSpace ℂ K}
    (hψ : ψ ∈ centralIsotypicSpace J ζ) :
    rightRegOp g ψ ∈ centralIsotypicSpace J ζ := by
  rw [mem_centralIsotypicSpace_iff] at hψ ⊢
  have hcomm : rightRegOp J (rightRegOp g ψ) = rightRegOp g (rightRegOp J ψ) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← rightRegOp_mul, ← rightRegOp_mul,
      Subgroup.mem_center_iff.mp hJ g]
  rw [hcomm, hψ, map_smul]

/-- Restriction of the right-regular operator `rightRegOp g` to the invariant subspace
`centralIsotypicSpace J ζ` for a central element $J \in Z(K)$. -/
noncomputable def centralIsotypicOp {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ :=
  (rightRegOp g).restrict (fun _ hψ ↦ rightRegOp_mem_centralIsotypicSpace hJ ζ g hψ)

/-- Unfolding identity for `centralIsotypicOp` as the restriction of `rightRegOp g`. -/
lemma centralIsotypicOp_def {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    centralIsotypicOp hJ ζ g =
      (rightRegOp g).restrict (fun _ hψ ↦ rightRegOp_mem_centralIsotypicSpace hJ ζ g hψ) :=
  rfl

/-- Coercion to `EuclideanSpace ℂ K` of `centralIsotypicOp hJ ζ g ψ` agrees with
`rightRegOp g ψ.1`. -/
@[simp, grind =]
lemma centralIsotypicOp_apply_coe {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) (ψ : centralIsotypicSpace J ζ) :
    ((centralIsotypicOp hJ ζ g ψ : centralIsotypicSpace J ζ) : EuclideanSpace ℂ K) =
      rightRegOp g ψ.1 :=
  rfl

/-- At the identity $1 \in K$, the restricted operator `centralIsotypicOp hJ ζ 1` is $1$. -/
@[simp, grind =]
lemma centralIsotypicOp_one {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) :
    centralIsotypicOp hJ ζ 1 = 1 := by
  ext ψ : 1
  apply Subtype.ext
  rw [centralIsotypicOp_apply_coe, rightRegOp_one, one_apply_eq_self, one_apply_eq_self]

/-- Restricted right-regular operators on `centralIsotypicSpace J ζ` respect group
multiplication. -/
lemma centralIsotypicOp_mul {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (a b : K) :
    centralIsotypicOp hJ ζ (a * b) = centralIsotypicOp hJ ζ a * centralIsotypicOp hJ ζ b := by
  ext ψ : 1
  apply Subtype.ext
  rw [centralIsotypicOp_apply_coe, mul_apply_eq_comp, centralIsotypicOp_apply_coe,
    centralIsotypicOp_apply_coe, rightRegOp_mul, mul_apply_eq_comp]

/-- Restricted right-regular operators on `centralIsotypicSpace J ζ` respect natural powers. -/
lemma centralIsotypicOp_pow {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) (n : ℕ) :
    centralIsotypicOp hJ ζ (g ^ n) = centralIsotypicOp hJ ζ g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, centralIsotypicOp_mul, ih, pow_succ]

/-- On `centralIsotypicSpace J ζ`, the central element $J$ acts via `centralIsotypicOp` as the
scalar multiple $\zeta \cdot 1$. -/
lemma centralIsotypicOp_apply_central {K : Type*} [Group K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) :
    centralIsotypicOp hJ ζ J = ζ • 1 := by
  ext ψ : 1
  apply Subtype.ext
  rw [centralIsotypicOp_apply_coe, LinearMap.smul_apply, one_apply_eq_self, SetLike.val_smul,
    (mem_centralIsotypicSpace_iff J ζ ψ.1).mp ψ.2]

/-- On a finite group $K$, the Hilbert-space adjoint `star (centralIsotypicOp hJ ζ g)` on
`centralIsotypicSpace J ζ` equals `centralIsotypicOp hJ ζ g⁻¹`. -/
lemma star_centralIsotypicOp {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    star (centralIsotypicOp hJ ζ g) = centralIsotypicOp hJ ζ g⁻¹ := by
  apply LinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left, Submodule.coe_inner,
    Submodule.coe_inner, centralIsotypicOp_apply_coe, centralIsotypicOp_apply_coe,
    ← star_rightRegOp g, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Every restricted operator `centralIsotypicOp hJ ζ g` of a finite group $K$ is unitary on
`centralIsotypicSpace J ζ`. -/
lemma centralIsotypicOp_mem_unitary {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    centralIsotypicOp hJ ζ g ∈
      unitary (centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ) := by
  rw [Unitary.mem_iff, star_centralIsotypicOp, ← centralIsotypicOp_mul, ← centralIsotypicOp_mul,
    inv_mul_cancel, mul_inv_cancel, centralIsotypicOp_one]
  exact ⟨rfl, rfl⟩

/-- Unitary subrepresentation $K \to_* \mathrm{U}(W_\zeta(J))$ on the $\zeta$-eigenspace of a
central element $J \in Z(K)$ of a finite group $K$. -/
noncomputable def centralIsotypicUnitaryHom {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) :
    K →* unitary (centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ) where
  toFun g := ⟨centralIsotypicOp hJ ζ g, centralIsotypicOp_mem_unitary hJ ζ g⟩
  map_one' := Subtype.ext (centralIsotypicOp_one hJ ζ)
  map_mul' a b := Subtype.ext (centralIsotypicOp_mul hJ ζ a b)

/-- Unfolding identity for `centralIsotypicUnitaryHom` at $g \in K$. -/
lemma centralIsotypicUnitaryHom_def {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    centralIsotypicUnitaryHom hJ ζ g =
      ⟨centralIsotypicOp hJ ζ g, centralIsotypicOp_mem_unitary hJ ζ g⟩ :=
  rfl

/-- Underlying linear operator of `centralIsotypicUnitaryHom hJ ζ g` on
`centralIsotypicSpace J ζ`. -/
@[simp, grind =]
lemma centralIsotypicUnitaryHom_apply_coe {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) (g : K) :
    ((centralIsotypicUnitaryHom hJ ζ g :
      unitary (centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ)) :
      centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ) =
      centralIsotypicOp hJ ζ g :=
  rfl

/-- On `centralIsotypicSpace J ζ`, the central element $J$ acts via `centralIsotypicUnitaryHom` as
the scalar multiple $\zeta \cdot 1$. -/
theorem centralIsotypicUnitaryHom_apply_central {K : Type*} [Group K] [Fintype K] {J : K}
    (hJ : J ∈ Subgroup.center K) (ζ : ℂ) :
    ((centralIsotypicUnitaryHom hJ ζ J :
      unitary (centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ)) :
      centralIsotypicSpace J ζ →ₗ[ℂ] centralIsotypicSpace J ζ) = ζ • 1 := by
  rw [centralIsotypicUnitaryHom_apply_coe, centralIsotypicOp_apply_central]

/-- For any finite group $K$ and non-identity element $J \in K$ ($J \ne 1$), the standard
primitive $\mathrm{orderOf}(J)$-th root of unity $\exp(2\pi i / \mathrm{orderOf}(J))$ is distinct
from $1$. -/
lemma stdPrimitiveRoot_orderOf_ne_one {K : Type*} [Group K] [Finite K] {J : K}
    (hJ_ne : J ≠ 1) :
    stdPrimitiveRoot (orderOf J) ≠ 1 := by
  have hm_pos : 0 < orderOf J := orderOf_pos J
  have hm_ne_one : orderOf J ≠ 1 := fun h1 ↦ hJ_ne (orderOf_eq_one_iff.mp h1)
  exact stdPrimitiveRoot_ne_one (lt_of_le_of_ne hm_pos hm_ne_one.symm)

/-- **Nontriviality of the Central Eigenspace**: for any finite group $K$ and non-identity element
$J \in K$ ($J \ne 1$) of order $m = \mathrm{orderOf}(J) \ge 2$, the eigenspace
`centralIsotypicSpace J (stdPrimitiveRoot m)` is nontrivial. -/
theorem nontrivial_centralIsotypicSpace_stdPrimitiveRoot {K : Type*} [Group K] [Finite K]
    {J : K} (hJ_ne : J ≠ 1) :
    Nontrivial (centralIsotypicSpace J (stdPrimitiveRoot (orderOf J))) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  set m := orderOf J
  set ζ := stdPrimitiveRoot m
  have hm_pos : 0 < m := orderOf_pos J
  have hm_ne_one : m ≠ 1 := fun h1 ↦ hJ_ne (orderOf_eq_one_iff.mp h1)
  have hm_gt_one : 1 < m := lt_of_le_of_ne hm_pos hm_ne_one.symm
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  let _ : Fact (1 < m) := ⟨hm_gt_one⟩
  have hζ_prim : IsPrimitiveRoot ζ m := isPrimitiveRoot_stdPrimitiveRoot m
  have hpow_J : rightRegOp J ^ m = 1 := by
    rw [← rightRegOp_pow, pow_orderOf_eq_one, rightRegOp_one]
  let δ₁ : EuclideanSpace ℂ K := EuclideanSpace.single (1 : K) (1 : ℂ)
  let ψ : EuclideanSpace ℂ K := spectralProjSingle ζ (rightRegOp J) (1 : ZMod m) δ₁
  have hψ_mem : ψ ∈ centralIsotypicSpace J ζ := by
    rw [mem_centralIsotypicSpace_iff]
    dsimp only [ψ]
    rw [← mul_apply_eq_comp, mul_spectralProjSingle_left hζ_prim hpow_J (1 : ZMod m),
      LinearMap.smul_apply, ZMod.val_one m, pow_one]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have heval : ψ.ofLp 1 = 0 := by rw [h0]; rfl
    have hψ_eval : ψ.ofLp 1 = (m : ℂ)⁻¹ := by
      have hsum_ofLp (f : ZMod m → EuclideanSpace ℂ K) :
          (∑ k : ZMod m, f k).ofLp 1 = ∑ k : ZMod m, (f k).ofLp 1 :=
        map_sum (AddMonoidHom.mk' (fun v : EuclideanSpace ℂ K ↦ v.ofLp 1)
          (fun _ _ ↦ rfl)) f Finset.univ
      have hψ_def : ψ = (m : ℂ)⁻¹ • ∑ k : ZMod m,
          (ζ ^ (-k * 1).val) • ((rightRegOp J ^ k.val) δ₁) := by
        dsimp only [ψ]
        rw [spectralProjSingle_apply, LinearMap.smul_apply, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply]
      rw [hψ_def, PiLp.smul_apply, smul_eq_mul, hsum_ofLp]
      have hterm (k : ZMod m) :
          ((ζ ^ (-k * 1).val) • ((rightRegOp J ^ k.val) δ₁)).ofLp 1 =
            if k = 0 then 1 else 0 := by
        rw [PiLp.smul_apply, smul_eq_mul, ← rightRegOp_pow, rightRegOp_apply_ofLp, one_mul]
        by_cases hk : k = 0
        · subst hk; simp [δ₁]
        · have hk_val_ne : k.val ≠ 0 := fun hv ↦ hk ((ZMod.val_eq_zero k).mp hv)
          have hJ_pow_ne : J ^ k.val ≠ 1 := pow_ne_one_of_lt_orderOf hk_val_ne (ZMod.val_lt k)
          have hδ_zero : δ₁.ofLp (J ^ k.val) = 0 := by simp [δ₁, hJ_pow_ne]
          rw [hδ_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    rw [hψ_eval] at heval
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') heval
  exact ⟨⟨⟨ψ, hψ_mem⟩, 0, fun hEq ↦ hψ_ne (congr_arg Subtype.val hEq)⟩⟩

/-- For any finite group $K$ and non-identity element $J \in K$ ($J \ne 1$), the complex dimension
$\dim_{\mathbb{C}} W_{\zeta_J}(J)$ of `centralIsotypicSpace J (stdPrimitiveRoot (orderOf J))` is at
least $1$. -/
lemma one_le_finrank_centralIsotypicSpace_stdPrimitiveRoot {K : Type*} [Group K] [Finite K]
    {J : K} (hJ_ne : J ≠ 1) :
    1 ≤ Module.finrank ℂ (centralIsotypicSpace J (stdPrimitiveRoot (orderOf J))) := by
  have _ : Nontrivial (centralIsotypicSpace J (stdPrimitiveRoot (orderOf J))) :=
    nontrivial_centralIsotypicSpace_stdPrimitiveRoot hJ_ne
  exact Nat.succ_le_of_lt Module.finrank_pos

universe u in
/-- **Existential Packaging of Central Separating Finite-Dimensional Unitary Representation**: for
every finite group $K$ and non-identity central element $J \in Z(K)$, there exist a nontrivial
finite-dimensional complex Hilbert space $W$ (in the same universe as $K$), a unitary representation
$\rho : K \to_* \mathrm{U}(W)$, and a scalar $\zeta \in \mathbb{C} \setminus \{1\}$ of unit norm
such that $\rho(J) = \zeta \cdot 1$. -/
theorem exists_centralSeparatingUnitaryRep {K : Type u} [Group K] [Finite K] {J : K}
    (hJ_center : J ∈ Subgroup.center K) (hJ_ne : J ≠ 1) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : FiniteDimensional ℂ W) (_ : Nontrivial W)
      (ρ : K →* unitary (W →ₗ[ℂ] W)) (ζ : ℂ),
      ζ ≠ 1 ∧ ‖ζ‖ = 1 ∧ ((ρ J : unitary (W →ₗ[ℂ] W)) : W →ₗ[ℂ] W) = ζ • 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let m := orderOf J
  have hζ_ne : stdPrimitiveRoot m ≠ 1 := stdPrimitiveRoot_orderOf_ne_one hJ_ne
  have hW_nontriv : Nontrivial (centralIsotypicSpace J (stdPrimitiveRoot m)) :=
    nontrivial_centralIsotypicSpace_stdPrimitiveRoot hJ_ne
  have hζ_norm : ‖stdPrimitiveRoot m‖ = 1 := norm_stdPrimitiveRoot m
  exact ⟨centralIsotypicSpace J (stdPrimitiveRoot m), inferInstance, inferInstance, inferInstance,
    hW_nontriv, centralIsotypicUnitaryHom hJ_center (stdPrimitiveRoot m), stdPrimitiveRoot m,
    hζ_ne, hζ_norm, centralIsotypicUnitaryHom_apply_central hJ_center (stdPrimitiveRoot m)⟩

/-- Active non-vacuity witness on the concrete nontrivial finite group `Multiplicative (ZMod 2)`:
the non-identity central element `Multiplicative.ofAdd 1` satisfies all hypotheses of
`exists_centralSeparatingUnitaryRep` and admits a nontrivial finite-dimensional unitary
representation separating it from `1` by a unit-modulus scalar $\zeta \ne 1$. -/
theorem exists_centralSeparatingUnitaryRep_zmod_two :
    ∃ (K : Type) (_ : Group K) (_ : Fintype K) (_ : Nontrivial K) (J : K),
      J ∈ Subgroup.center K ∧ J ≠ 1 ∧
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
        (_ : FiniteDimensional ℂ W) (_ : Nontrivial W)
        (ρ : K →* unitary (W →ₗ[ℂ] W)) (ζ : ℂ),
        ζ ≠ 1 ∧ ‖ζ‖ = 1 ∧ ((ρ J : unitary (W →ₗ[ℂ] W)) : W →ₗ[ℂ] W) = ζ • 1 := by
  let K := Multiplicative (ZMod 2)
  let J : K := Multiplicative.ofAdd (1 : ZMod 2)
  have hJ_center : J ∈ Subgroup.center K := Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g J
  have hJ_ne : J ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  exact ⟨K, inferInstance, inferInstance, inferInstance, J, hJ_center, hJ_ne,
    exists_centralSeparatingUnitaryRep hJ_center hJ_ne⟩

/-- Non-vacuity and non-tautology witness for `centralIsotypicSpace` on the concrete nontrivial
finite group `Multiplicative (ZMod 2)`: at `J = Multiplicative.ofAdd 1` and
`ζ = stdPrimitiveRoot (orderOf J)`, there exist both a nonzero eigenvector in
`centralIsotypicSpace J ζ` and a vector outside `centralIsotypicSpace J ζ`. -/
theorem exists_mem_and_notMem_centralIsotypicSpace_zmod_two :
    let J : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let ζ : ℂ := stdPrimitiveRoot (orderOf J)
    (∃ ψ : EuclideanSpace ℂ (Multiplicative (ZMod 2)),
      ψ ≠ 0 ∧ ψ ∈ centralIsotypicSpace J ζ) ∧
    (∃ φ : EuclideanSpace ℂ (Multiplicative (ZMod 2)),
      φ ∉ centralIsotypicSpace J ζ) := by
  dsimp only
  set J : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  set ζ : ℂ := stdPrimitiveRoot (orderOf J)
  have hJ_ne : J ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  have _ : Nontrivial (centralIsotypicSpace J ζ) :=
    nontrivial_centralIsotypicSpace_stdPrimitiveRoot hJ_ne
  obtain ⟨⟨ψ, hψ⟩, hψ_ne⟩ := exists_ne (0 : centralIsotypicSpace J ζ)
  refine ⟨⟨ψ, fun h0 ↦ hψ_ne (Subtype.ext h0), hψ⟩, ?_⟩
  let δ₁ : EuclideanSpace ℂ (Multiplicative (ZMod 2)) := EuclideanSpace.single 1 1
  refine ⟨δ₁, fun hmem ↦ ?_⟩
  rw [mem_centralIsotypicSpace_iff] at hmem
  have heval := congr_arg (fun v : EuclideanSpace ℂ (Multiplicative (ZMod 2)) ↦ v.ofLp 1) hmem
  rw [rightRegOp_apply_ofLp, one_mul, PiLp.smul_apply, smul_eq_mul] at heval
  have hδJ : δ₁.ofLp J = 0 := by simp [δ₁, hJ_ne.symm]
  have hδ1 : δ₁.ofLp 1 = 1 := by simp [δ₁]
  rw [hδJ, hδ1, mul_one] at heval
  have hζ_norm : ‖ζ‖ = 1 := norm_stdPrimitiveRoot (orderOf J)
  rw [← heval, norm_zero] at hζ_norm
  exact zero_ne_one hζ_norm

end CentralIsotypicSubrepresentation

end QuantumInformation
