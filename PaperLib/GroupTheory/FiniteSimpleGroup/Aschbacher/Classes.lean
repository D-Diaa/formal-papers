module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.PGroup.Extraspecial

/-!
# Aschbacher's Eight Geometric Subgroup Collections and Residual Class $\mathcal{S}$

This module builds on `PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces` to define the
projective semilinear stabilizers and membership predicates for Aschbacher's eight geometric
collections $\mathcal{C}_1(G), \dots, \mathcal{C}_8(G)$ and the residual almost simple class
$\mathcal{S}(G)$ inside $\mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$.

## Main declarations

- `Aschbacher.projectiveSubspaceStabilizer`, `Aschbacher.projectiveDecompositionStabilizer`,
  `Aschbacher.projectiveExtensionStabilizer`, `Aschbacher.projectiveTensorProductStabilizer`,
  `Aschbacher.projectiveSubfieldStabilizer`, `Aschbacher.projectiveTensorInducedStabilizer`,
  `Aschbacher.projectiveFormSimilitudeStabilizer`,
  `Aschbacher.projectiveQuadraticSimilitudeStabilizer`,
  `Aschbacher.IsAbsolutelyIrreducibleMatrixSubgroup`, `Aschbacher.IsSymplecticTypeTwoGroup`,
  `Aschbacher.IsSymplecticTypeRSubgroup`.
- `Aschbacher.IsTotallyIsotropicSubspace`, `Aschbacher.IsNondegenerateSubspace`,
  `Aschbacher.IsAdmissibleC1Subspace`, `Aschbacher.IsFormCompatibleC2Decomposition`,
  `Aschbacher.IsAdmissibleC2Decomposition`, `Aschbacher.IsNonisometricTensorDecomposition`,
  `Aschbacher.IsC8SubformStabilizer`.
- `Aschbacher.IsInAschbacherC1`–`Aschbacher.IsInAschbacherC8`, `Aschbacher.ClassIndex`,
  `Aschbacher.IsInClass`, `Aschbacher.IsRealizableOverProperSubfield`,
  `Aschbacher.PreservesNontrivialTensor`, `Aschbacher.IsInClassS`.
-/

@[expose] public section

namespace Aschbacher

open Matrix

section GeometricStabilizers

/-- Projective semilinear stabilizer in $\mathrm{P\Gamma L}_n(K)$ of a subspace $W \le K^n$. -/
def projectiveSubspaceStabilizer {n : ℕ} {K : Type*} [CommRing K]
    (W : Submodule K (Fin n → K)) : Subgroup (ProjectiveGammaLinearGroup n K) where
  carrier := {g | projectiveGammaMapSubmodule g W = W}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change projectiveGammaMapSubmodule (g₁ * g₂) W = W; rw [projectiveGammaMapSubmodule_mul, h₂, h₁]
  one_mem' := projectiveGammaMapSubmodule_one W
  inv_mem' {g} hg := by
    change projectiveGammaMapSubmodule g⁻¹ W = W
    have hmul : projectiveGammaMapSubmodule g⁻¹ (projectiveGammaMapSubmodule g W) = W := by
      rw [← projectiveGammaMapSubmodule_mul, inv_mul_cancel, projectiveGammaMapSubmodule_one]
    rwa [hg] at hmul

/-- Membership characterization for `Aschbacher.projectiveSubspaceStabilizer`. -/
@[simp, grind =] theorem mem_projectiveSubspaceStabilizer_iff {n : ℕ} {K : Type*} [CommRing K]
    (W : Submodule K (Fin n → K)) {g : ProjectiveGammaLinearGroup n K} :
    g ∈ projectiveSubspaceStabilizer W ↔ projectiveGammaMapSubmodule g W = W := Iff.rfl

/-- Projective semilinear stabilizer permuting a subspace family $\{V_i\}_{i=1}^t$. -/
def projectiveDecompositionStabilizer {n t : ℕ} {K : Type*} [CommRing K]
    (decomp : Fin t → Submodule K (Fin n → K)) : Subgroup (ProjectiveGammaLinearGroup n K) where
  carrier := {g | (∀ i, projectiveGammaMapSubmodule g (decomp i) ∈ Set.range decomp) ∧
    (∀ i, projectiveGammaMapSubmodule g⁻¹ (decomp i) ∈ Set.range decomp)}
  mul_mem' {g₁ g₂} h₁ h₂ :=
    ⟨fun i ↦ by obtain ⟨j, hj⟩ := h₂.1 i; rw [projectiveGammaMapSubmodule_mul, ← hj]; exact h₁.1 j,
     fun i ↦ by obtain ⟨j, hj⟩ := h₁.2 i
                rw [_root_.mul_inv_rev, projectiveGammaMapSubmodule_mul, ← hj]; exact h₂.2 j⟩
  one_mem' := ⟨fun i ↦ ⟨i, (projectiveGammaMapSubmodule_one _).symm⟩,
    fun i ↦ ⟨i, by rw [inv_one, projectiveGammaMapSubmodule_one]⟩⟩
  inv_mem' {g} hg := ⟨hg.2, fun i ↦ by simpa only [inv_inv] using hg.1 i⟩

/-- Projective semilinear stabilizer of an $L$-module structure $\iota : L \to \mathrm{End}_K$. -/
def projectiveExtensionStabilizer {n : ℕ} {K L : Type*} [CommRing K] [CommRing L]
    (ι : L →+* ((Fin n → K) →ₗ[K] (Fin n → K))) : Subgroup (ProjectiveGammaLinearGroup n K) :=
  ({ carrier := {ĝ | ∃ τ : RingAut L, ∀ a v, ĝ • (ι a v) = ι (τ a) (ĝ • v)}
     mul_mem' := fun {ĝ₁ ĝ₂} ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ ↦ ⟨τ₁ * τ₂, fun a v ↦ by
       rw [mul_smul, h₂ a v, h₁ (τ₂ a) (ĝ₂ • v), ← mul_smul, RingAut.mul_apply]⟩
     one_mem' := ⟨1, fun a v ↦ by simp only [one_smul, RingAut.one_apply]⟩
     inv_mem' := fun {ĝ} ⟨τ, hτ⟩ ↦ ⟨τ⁻¹, fun a v ↦ by
       have h := hτ (τ⁻¹ a) (ĝ⁻¹ • v)
       rw [show τ (τ⁻¹ a) = a by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply],
         smul_inv_smul] at h; exact inv_smul_eq_iff.mpr h.symm⟩ } :
    Subgroup (GammaLinearGroup n K)).map (mkProjectiveGammaLinear n K)

/-- Projective semilinear stabilizer of a tensor decomposition
$\varphi : K^n \simeq_K K^{n_1} \otimes_K K^{n_2}$. -/
def projectiveTensorProductStabilizer {n n₁ n₂ : ℕ} {K : Type*} [CommRing K]
    (φ : (Fin n → K) ≃ₗ[K] TensorProduct K (Fin n₁ → K) (Fin n₂ → K)) :
    Subgroup (ProjectiveGammaLinearGroup n K) :=
  ({ carrier := {ĝ | ∃ (A₁ : GL (Fin n₁) K) (A₂ : GL (Fin n₂) K), ∀ v₁ v₂,
      φ (ĝ • φ.symm (TensorProduct.tmul K v₁ v₂)) = TensorProduct.tmul K
        ((⟨A₁, ĝ.right⟩ : GammaLinearGroup n₁ K) • v₁)
        ((⟨A₂, ĝ.right⟩ : GammaLinearGroup n₂ K) • v₂)}
     mul_mem' := fun {ĝ₁ ĝ₂} ⟨A₁, A₂, h₁⟩ ⟨B₁, B₂, h₂⟩ ↦
       ⟨((⟨A₁, ĝ₁.right⟩ : GammaLinearGroup n₁ K) * ⟨B₁, ĝ₂.right⟩).left,
        ((⟨A₂, ĝ₁.right⟩ : GammaLinearGroup n₂ K) * ⟨B₂, ĝ₂.right⟩).left, fun v₁ v₂ ↦ by
         rw [show φ ((ĝ₁ * ĝ₂) • φ.symm (TensorProduct.tmul K v₁ v₂)) =
             φ (ĝ₁ • φ.symm (φ (ĝ₂ • φ.symm (TensorProduct.tmul K v₁ v₂)))) by
           rw [LinearEquiv.symm_apply_apply, mul_smul], h₂ v₁ v₂, h₁]
         exact congrArg₂ (TensorProduct.tmul K)
           (mul_smul (⟨A₁, ĝ₁.right⟩ : GammaLinearGroup n₁ K) ⟨B₁, ĝ₂.right⟩ v₁).symm
           (mul_smul (⟨A₂, ĝ₁.right⟩ : GammaLinearGroup n₂ K) ⟨B₂, ĝ₂.right⟩ v₂).symm⟩
     one_mem' := ⟨1, 1, fun v₁ v₂ ↦ by
       change φ ((1 : GammaLinearGroup n K) • φ.symm (TensorProduct.tmul K v₁ v₂)) =
         TensorProduct.tmul K ((1 : GammaLinearGroup n₁ K) • v₁)
           ((1 : GammaLinearGroup n₂ K) • v₂)
       simp only [one_smul, LinearEquiv.apply_symm_apply]⟩
     inv_mem' := fun {ĝ} ⟨A₁, A₂, h⟩ ↦
       ⟨((⟨A₁, ĝ.right⟩ : GammaLinearGroup n₁ K)⁻¹).left,
        ((⟨A₂, ĝ.right⟩ : GammaLinearGroup n₂ K)⁻¹).left, fun v₁ v₂ ↦ by
         set g₁ : GammaLinearGroup n₁ K := ⟨A₁, ĝ.right⟩
         set g₂ : GammaLinearGroup n₂ K := ⟨A₂, ĝ.right⟩
         have hs := h (g₁⁻¹ • v₁) (g₂⁻¹ • v₂); simp only [smul_inv_smul] at hs
         rw [show ĝ⁻¹ • φ.symm (TensorProduct.tmul K v₁ v₂) =
             φ.symm (TensorProduct.tmul K (g₁⁻¹ • v₁) (g₂⁻¹ • v₂)) by
           rw [← hs, LinearEquiv.symm_apply_apply, inv_smul_smul],
           LinearEquiv.apply_symm_apply]; rfl⟩ } :
    Subgroup (GammaLinearGroup n K)).map (mkProjectiveGammaLinear n K)

/-- Projective semilinear stabilizer of the $K_0$-span of a $K$-basis $b$ modulo $K^\times$. -/
def projectiveSubfieldStabilizer {n : ℕ} {K : Type*} [Field K]
    (b : (Fin n → K) ≃ₗ[K] (Fin n → K)) (K₀ : Subfield K) :
    Subgroup (ProjectiveGammaLinearGroup n K) :=
  ({ carrier := {ĝ |
      (∃ c : Kˣ, ∀ v, (∀ i, v i ∈ K₀) → ∀ i, (b.symm ((c : K) • (ĝ • b v))) i ∈ K₀) ∧
      (∃ d : Kˣ, ∀ v, (∀ i, v i ∈ K₀) → ∀ i, (b.symm ((d : K) • (ĝ⁻¹ • b v))) i ∈ K₀)}
     mul_mem' := fun {ĝ₁ ĝ₂} ⟨⟨c₁, h₁⟩, ⟨d₁, k₁⟩⟩ ⟨⟨c₂, h₂⟩, ⟨d₂, k₂⟩⟩ ↦
       ⟨⟨c₁ * Units.map ĝ₁.right.toRingHom.toMonoidHom c₂, fun v hv i ↦ by
          have hs := h₁ (b.symm ((c₂ : K) • (ĝ₂ • b v))) (h₂ v hv) i
          rw [LinearEquiv.apply_symm_apply, gammaLinearGroup_smul_scalar] at hs
          change b.symm (((c₁ : K) * ĝ₁.right (c₂ : K)) • ((ĝ₁ * ĝ₂) • b v)) i ∈ K₀
          rwa [mul_smul, mul_smul]⟩,
        ⟨d₂ * Units.map ĝ₂⁻¹.right.toRingHom.toMonoidHom d₁, fun v hv i ↦ by
          have hs := k₂ (b.symm ((d₁ : K) • (ĝ₁⁻¹ • b v))) (k₁ v hv) i
          rw [LinearEquiv.apply_symm_apply, gammaLinearGroup_smul_scalar] at hs
          change b.symm (((d₂ : K) * ĝ₂⁻¹.right (d₁ : K)) • ((ĝ₁ * ĝ₂)⁻¹ • b v)) i ∈ K₀
          rwa [_root_.mul_inv_rev, mul_smul, mul_smul]⟩⟩
     one_mem' := ⟨⟨1, fun v hv i ↦ by
       simpa only [Units.val_one, one_smul, LinearEquiv.symm_apply_apply] using hv i⟩,
       ⟨1, fun v hv i ↦ by
         simpa only [Units.val_one, inv_one, one_smul, LinearEquiv.symm_apply_apply] using hv i⟩⟩
     inv_mem' := fun {ĝ} ⟨h₁, h₂⟩ ↦ ⟨h₂, by simpa only [inv_inv] using h₁⟩ } :
    Subgroup (GammaLinearGroup n K)).map (mkProjectiveGammaLinear n K)

/-- Projective semilinear wreath stabilizer of a tensor-induced decomposition
$\varphi : K^n \simeq_K ((\mathrm{Fin}\ t \to \mathrm{Fin}\ d) \to K)$. -/
def projectiveTensorInducedStabilizer {n t d : ℕ} {K : Type*} [CommRing K]
    (φ : (Fin n → K) ≃ₗ[K] ((Fin t → Fin d) → K)) :
    Subgroup (ProjectiveGammaLinearGroup n K) :=
  ({ carrier := {ĝ | ∃ (π : Equiv.Perm (Fin t)) (A : Fin t → GL (Fin d) K),
      ∀ F : Fin t → Fin d → K, φ (ĝ • φ.symm (fun idx ↦ ∏ s, F s (idx s))) =
        fun idx ↦ ∏ s, ((⟨A s, ĝ.right⟩ : GammaLinearGroup d K) • F (π.symm s)) (idx s)}
     mul_mem' := fun {ĝ₁ ĝ₂} ⟨π₁, A₁, h₁⟩ ⟨π₂, A₂, h₂⟩ ↦
       ⟨π₁ * π₂,
        fun s ↦ ((⟨A₁ s, ĝ₁.right⟩ : GammaLinearGroup d K) * ⟨A₂ (π₁.symm s), ĝ₂.right⟩).left,
        fun F ↦ by
         rw [show φ ((ĝ₁ * ĝ₂) • φ.symm (fun idx ↦ ∏ s, F s (idx s))) =
             φ (ĝ₁ • φ.symm (φ (ĝ₂ • φ.symm (fun idx ↦ ∏ s, F s (idx s))))) by
           rw [LinearEquiv.symm_apply_apply, mul_smul], h₂ F, h₁]
         ext idx; exact Finset.prod_congr rfl fun s _ ↦ congr_fun
           (mul_smul (⟨A₁ s, ĝ₁.right⟩ : GammaLinearGroup d K)
             ⟨A₂ (π₁.symm s), ĝ₂.right⟩ (F (π₂.symm (π₁.symm s)))).symm (idx s)⟩
     one_mem' := ⟨1, fun _ ↦ 1, fun F ↦ by
       change φ ((1 : GammaLinearGroup n K) • φ.symm (fun idx ↦ ∏ s, F s (idx s))) =
         fun idx ↦ ∏ s, ((1 : GammaLinearGroup d K) • F s) (idx s)
       simp only [one_smul, LinearEquiv.apply_symm_apply]⟩
     inv_mem' := fun {ĝ} ⟨π, A, h⟩ ↦
       ⟨π⁻¹, fun s ↦ ((⟨A (π s), ĝ.right⟩ : GammaLinearGroup d K)⁻¹).left, fun F ↦ by
         let g : Fin t → GammaLinearGroup d K := fun s ↦ ⟨A s, ĝ.right⟩
         have hs := h (fun s ↦ (g (π s))⁻¹ • F (π s))
         rw [show (fun idx : Fin t → Fin d ↦
             ∏ s, (g s • ((g (π (π.symm s)))⁻¹ • F (π (π.symm s)))) (idx s)) =
             fun idx ↦ ∏ s, F s (idx s) by
           ext idx; exact Finset.prod_congr rfl fun s _ ↦ by
             rw [Equiv.apply_symm_apply, smul_inv_smul]] at hs
         rw [show ĝ⁻¹ • φ.symm (fun idx ↦ ∏ s, F s (idx s)) =
             φ.symm (fun idx ↦ ∏ s, ((g (π s))⁻¹ • F (π s)) (idx s)) by
           rw [← hs, LinearEquiv.symm_apply_apply, inv_smul_smul],
           LinearEquiv.apply_symm_apply]; rfl⟩ } :
    Subgroup (GammaLinearGroup n K)).map (mkProjectiveGammaLinear n K)

/-- Projective semilinear similitude stabilizer of a binary form $\beta : K^n \times K^n \to K$.
-/
def projectiveFormSimilitudeStabilizer {n : ℕ} {K : Type*} [CommRing K]
    (β : (Fin n → K) → (Fin n → K) → K) : Subgroup (ProjectiveGammaLinearGroup n K) :=
  ({ carrier := {ĝ | ∃ c : Kˣ, ∀ u v, β (ĝ • u) (ĝ • v) = (c : K) * ĝ.right (β u v)}
     mul_mem' := fun {ĝ₁ ĝ₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
       ⟨c₁ * Units.map ĝ₁.right.toRingHom.toMonoidHom c₂, fun u v ↦ by
         rw [mul_smul, mul_smul, h₁, h₂, map_mul]; exact (mul_assoc _ _ _).symm⟩
     one_mem' := ⟨1, fun u v ↦ by
       simp only [one_smul, Units.val_one, one_mul, SemidirectProduct.one_right,
         RingAut.one_apply]⟩
     inv_mem' := fun {ĝ} ⟨c, hc⟩ ↦
       ⟨(Units.map ĝ⁻¹.right.toRingHom.toMonoidHom c)⁻¹, fun u v ↦ by
         let c' : Kˣ := Units.map ĝ⁻¹.right.toRingHom.toMonoidHom c
         have h := hc (ĝ⁻¹ • u) (ĝ⁻¹ • v); simp only [smul_inv_smul] at h
         have h' : ĝ⁻¹.right (β u v) = (c' : K) * β (ĝ⁻¹ • u) (ĝ⁻¹ • v) := by
           change ĝ.right.symm (β u v) = ĝ.right.symm (c : K) * β (ĝ⁻¹ • u) (ĝ⁻¹ • v)
           rw [h, map_mul, RingEquiv.symm_apply_apply]
         rw [h', ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩ } :
    Subgroup (GammaLinearGroup n K)).map (mkProjectiveGammaLinear n K)

/-- Projective semilinear similitude stabilizer of a quadratic form $Q : K^n \to K$. -/
def projectiveQuadraticSimilitudeStabilizer {n : ℕ} {K : Type*} [CommRing K]
    (Q : (Fin n → K) → K) : Subgroup (ProjectiveGammaLinearGroup n K) :=
  projectiveFormSimilitudeStabilizer (fun u _ ↦ Q u)

/-- Absolute irreducibility of $R \le \mathrm{GL}_n(K)$ via Burnside's density criterion. -/
def IsAbsolutelyIrreducibleMatrixSubgroup {n : ℕ} {K : Type*} [Field K]
    (R : Subgroup (GL (Fin n) K)) : Prop :=
  Submodule.span K {A : Matrix (Fin n) (Fin n) K | ∃ g ∈ R, g.val = A} = ⊤

/-- Characterization unfolding `Aschbacher.IsAbsolutelyIrreducibleMatrixSubgroup`. -/
@[simp, grind =] theorem isAbsolutelyIrreducibleMatrixSubgroup_iff {n : ℕ} {K : Type*} [Field K]
    (R : Subgroup (GL (Fin n) K)) : IsAbsolutelyIrreducibleMatrixSubgroup R ↔
      Submodule.span K {A : Matrix (Fin n) (Fin n) K | ∃ g ∈ R, g.val = A} = ⊤ := Iff.rfl

/-- A $2$-group of symplectic type with cyclic center of order $4$ ($2^{1+2m} \circ C_4$). -/
def IsSymplecticTypeTwoGroup {G : Type*} [Group G] (m : ℕ) : Prop :=
  IsPGroup 2 G ∧ Nat.card G = 2 ^ (2 * m + 2) ∧ Nat.card (commutator G) = 2 ∧
    Nat.card (Subgroup.center G) = 4 ∧ IsCyclic (Subgroup.center G) ∧
    Group.IsElementaryAbelianPGroup 2 (G ⧸ Subgroup.center G)

/-- A subgroup $R \le \mathrm{GL}_n(K)$ ($n = r^m$, $m \ge 1$) is a *symplectic-type $r$-subgroup*
if $R$ acts absolutely irreducibly with scalar center and is either extraspecial of order
$r^{2m+1}$ or (for $r = 2$) a symplectic-type $2$-group $2^{1+2m} \circ C_4$. -/
def IsSymplecticTypeRSubgroup {n : ℕ} {K : Type*} [Field K] (r m : ℕ)
    (R : Subgroup (GL (Fin n) K)) : Prop :=
  1 ≤ m ∧ n = r ^ m ∧ IsAbsolutelyIrreducibleMatrixSubgroup R ∧
    (∀ z ∈ Subgroup.center R, ∃ c : K, z.1.val = Matrix.scalar (Fin n) c) ∧
    ((IsExtraspecialPGroup r R ∧ Nat.card R = r ^ (2 * m + 1)) ∨
      (r = 2 ∧ IsSymplecticTypeTwoGroup (G := R) m))

/-- Characterization unfolding `Aschbacher.IsSymplecticTypeRSubgroup`. -/
@[grind =] theorem isSymplecticTypeRSubgroup_iff {n : ℕ} {K : Type*} [Field K] (r m : ℕ)
    (R : Subgroup (GL (Fin n) K)) : IsSymplecticTypeRSubgroup r m R ↔
      1 ≤ m ∧ n = r ^ m ∧ IsAbsolutelyIrreducibleMatrixSubgroup R ∧
        (∀ z ∈ Subgroup.center R, ∃ c : K, z.1.val = Matrix.scalar (Fin n) c) ∧
        ((IsExtraspecialPGroup r R ∧ Nat.card R = r ^ (2 * m + 1)) ∨
          (r = 2 ∧ IsSymplecticTypeTwoGroup (G := R) m)) := Iff.rfl

end GeometricStabilizers

section GeometricClasses

variable (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime]

/-- Predicate that a pairing $\kappa$ vanishes identically on $W \times W$. -/
def IsTotallyIsotropicSubspace {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (κ : V → V → K) (W : Submodule K V) : Prop := ∀ u ∈ W, ∀ v ∈ W, κ u v = 0

/-- Predicate that a pairing $\kappa$ has trivial left radical on $W$. -/
def IsNondegenerateSubspace {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (κ : V → V → K) (W : Submodule K V) : Prop := ∀ u ∈ W, (∀ v ∈ W, κ u v = 0) → u = 0

/-- Admissibility of a subspace $W \le V$ for Aschbacher's $\mathcal{C}_1$ collection. -/
def IsAdmissibleC1Subspace : Submodule (spec.BaseField p f) (spec.Space p f) → Prop :=
  match spec with
  | .linear _ => fun W ↦ W ≠ ⊥ ∧ W ≠ ⊤
  | .unitary n => fun W ↦ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (IsTotallyIsotropicSubspace (ClassicalSpaceSpec.polarPairing (.unitary n) p f) W ∨
        IsNondegenerateSubspace (ClassicalSpaceSpec.polarPairing (.unitary n) p f) W)
  | .symplectic m => fun W ↦ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (IsTotallyIsotropicSubspace (ClassicalSpaceSpec.polarPairing (.symplectic m) p f) W ∨
        IsNondegenerateSubspace (ClassicalSpaceSpec.polarPairing (.symplectic m) p f) W)
  | .orthogonal ε n => fun W ↦ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ((∀ w ∈ W, standardQuadraticForm ε n p f w = 0) ∨
        IsNondegenerateSubspace (ClassicalSpaceSpec.polarPairing (.orthogonal ε n) p f) W ∨
        (p = 2 ∧ Module.finrank (GaloisField p f) W = 1 ∧
          ∃ w ∈ W, standardQuadraticForm ε n p f w ≠ 0))

/-- Characterization of `Aschbacher.IsAdmissibleC1Subspace` for the linear family. -/
@[simp, grind =] theorem isAdmissibleC1Subspace_linear (n : ℕ)
    (W : Submodule (GaloisField p f) (Fin n → GaloisField p f)) :
    IsAdmissibleC1Subspace (.linear n) p f W ↔ W ≠ ⊥ ∧ W ≠ ⊤ := Iff.rfl

/-- Form compatibility of a direct-sum decomposition $V = \bigoplus_{i=1}^t V_i$ for
$\mathcal{C}_2$. -/
def IsFormCompatibleC2Decomposition (t : ℕ) :
    (Fin t → Submodule (spec.BaseField p f) (spec.Space p f)) → Prop :=
  match spec with
  | .linear _ => fun _ ↦ True
  | .orthogonal ε n => fun dec ↦
      ((∀ i j, i ≠ j → ∀ u ∈ dec i, ∀ v ∈ dec j,
          ClassicalSpaceSpec.polarPairing (.orthogonal ε n) p f u v = 0) ∧
        (∀ i, IsNondegenerateSubspace
          (ClassicalSpaceSpec.polarPairing (.orthogonal ε n) p f) (dec i)) ∧
        (∀ i j, ∃ (ψ : dec i ≃ₗ[GaloisField p f] dec j) (μ : (GaloisField p f)ˣ), ∀ w : dec i,
          standardQuadraticForm ε n p f (ψ w).1 =
            (μ : GaloisField p f) * standardQuadraticForm ε n p f w.1)) ∨
      (t = 2 ∧ ∀ i, ∀ w ∈ dec i, standardQuadraticForm ε n p f w = 0)
  | sp => fun dec ↦
      ((∀ i j, i ≠ j → ∀ u ∈ dec i, ∀ v ∈ dec j, sp.polarPairing p f u v = 0) ∧
        (∀ i, IsNondegenerateSubspace (sp.polarPairing p f) (dec i)) ∧
        (∀ i j, ∃ ψ : dec i ≃ₗ[sp.BaseField p f] dec j, ∀ u v : dec i,
          sp.polarPairing p f (ψ u) (ψ v) = sp.polarPairing p f u v)) ∨
      (t = 2 ∧ ∀ i, IsTotallyIsotropicSubspace (sp.polarPairing p f) (dec i))

/-- Admissibility of a direct-sum decomposition $V = \bigoplus_{i=1}^t V_i$ ($t \ge 2$,
$\dim V_i = n / t$) for Aschbacher's $\mathcal{C}_2$ collection. -/
def IsAdmissibleC2Decomposition (t : ℕ)
    (decomp : Fin t → Submodule (spec.BaseField p f) (spec.Space p f)) : Prop :=
  2 ≤ t ∧ iSupIndep decomp ∧ (⨆ i : Fin t, decomp i) = ⊤ ∧
    (∀ i : Fin t, 0 < Module.finrank (spec.BaseField p f) (decomp i) ∧
      Module.finrank (spec.BaseField p f) (decomp i) * t = spec.dim) ∧
    IsFormCompatibleC2Decomposition spec p f t decomp

/-- Form compatibility and non-isometry condition for a $\mathcal{C}_4$ tensor decomposition. -/
def IsNonisometricTensorDecomposition (n₁ n₂ : ℕ) :
    (spec.Space p f ≃ₗ[spec.BaseField p f]
      TensorProduct (spec.BaseField p f) (Fin n₁ → spec.BaseField p f)
        (Fin n₂ → spec.BaseField p f)) → Prop :=
  match spec with
  | .linear _ => fun _ ↦ n₁ ≠ n₂
  | sp => fun φ ↦
      ∃ (κ₁ : (Fin n₁ → sp.BaseField p f) → (Fin n₁ → sp.BaseField p f) → sp.BaseField p f)
        (κ₂ : (Fin n₂ → sp.BaseField p f) → (Fin n₂ → sp.BaseField p f) → sp.BaseField p f),
        (∀ u₁ v₁ u₂ v₂, sp.polarPairing p f
          (φ.symm (TensorProduct.tmul (sp.BaseField p f) u₁ u₂))
          (φ.symm (TensorProduct.tmul (sp.BaseField p f) v₁ v₂)) = κ₁ u₁ v₁ * κ₂ u₂ v₂) ∧
        (¬ ∃ (ψ : (Fin n₁ → sp.BaseField p f) ≃ₗ[sp.BaseField p f]
            (Fin n₂ → sp.BaseField p f)) (c : (sp.BaseField p f)ˣ),
          ∀ u v, κ₂ (ψ u) (ψ v) = (c : sp.BaseField p f) * κ₁ u v)

/-- Predicate that $S_8 \le \mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$ is the full projective
similitude stabilizer of a nondegenerate classical subform defining a smaller classical family
(with the Kleidman–Liebeck dimension and characteristic guards). -/
def IsC8SubformStabilizer :
    Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f)) → Prop :=
  match spec with
  | .linear n => fun S₈ ↦
      (4 ≤ n ∧ ∃ J : GL (Fin n) (GaloisField p f),
        Matrix.transpose J.val = -J.val ∧ (∀ i : Fin n, J.val i i = 0) ∧
        S₈ = projectiveFormSimilitudeStabilizer (fun u v ↦ dotProduct u (J.val.mulVec v))) ∨
      (3 ≤ n ∧ Odd p ∧ ∃ Q : QuadraticForm (GaloisField p f) (Fin n → GaloisField p f),
        (∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0) ∧
        S₈ = projectiveQuadraticSimilitudeStabilizer ⇑Q) ∨
      (3 ≤ n ∧ ∃ (σ₀ : RingAut (GaloisField p f)) (J : GL (Fin n) (GaloisField p f)),
        σ₀ ≠ 1 ∧ σ₀ * σ₀ = 1 ∧ (Matrix.transpose J.val).map σ₀.toRingHom = J.val ∧
        S₈ = projectiveFormSimilitudeStabilizer
          (fun u v ↦ dotProduct (fun i ↦ σ₀ (u i)) (J.val.mulVec v)))
  | .symplectic m => fun S₈ ↦
      p = 2 ∧ ∃ Q : QuadraticForm (GaloisField p f) (Fin (2 * m) → GaloisField p f),
        (∀ u v, QuadraticMap.polar ⇑Q u v =
          ClassicalSpaceSpec.polarPairing (.symplectic m) p f u v) ∧
        S₈ = projectiveQuadraticSimilitudeStabilizer ⇑Q
  | .unitary _ => fun _ ↦ False
  | .orthogonal _ _ => fun _ ↦ False

/-- Characterization of `Aschbacher.IsC8SubformStabilizer` for the unitary family. -/
@[simp, grind =] theorem isC8SubformStabilizer_unitary (n : ℕ)
    (S₈ : Subgroup (ProjectiveGammaLinearGroup n (GaloisField p (2 * f)))) :
    IsC8SubformStabilizer (.unitary n) p f S₈ ↔ False := Iff.rfl

/-- Characterization of `Aschbacher.IsC8SubformStabilizer` for the orthogonal families. -/
@[simp, grind =] theorem isC8SubformStabilizer_orthogonal (ε : OrthogonalSign) (n : ℕ)
    (S₈ : Subgroup (ProjectiveGammaLinearGroup n (GaloisField p f))) :
    IsC8SubformStabilizer (.orthogonal ε n) p f S₈ ↔ False := Iff.rfl

variable (G H : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f)))

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_1(G)$ (reducible stabilizers). -/
def IsInAschbacherC1 : Prop :=
  ∃ W, IsAdmissibleC1Subspace spec p f W ∧ H = G ⊓ projectiveSubspaceStabilizer W

/-- Characterization unfolding `Aschbacher.IsInAschbacherC1`. -/
@[grind =] theorem isInAschbacherC1_iff : IsInAschbacherC1 spec p f G H ↔
    ∃ W, IsAdmissibleC1Subspace spec p f W ∧ H = G ⊓ projectiveSubspaceStabilizer W := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_2(G)$ (imprimitive stabilizers). -/
def IsInAschbacherC2 : Prop :=
  ∃ (t : ℕ) (decomp : Fin t → Submodule (spec.BaseField p f) (spec.Space p f)),
    IsAdmissibleC2Decomposition spec p f t decomp ∧ H = G ⊓ projectiveDecompositionStabilizer decomp

/-- Characterization unfolding `Aschbacher.IsInAschbacherC2`. -/
@[grind =] theorem isInAschbacherC2_iff : IsInAschbacherC2 spec p f G H ↔
    ∃ (t : ℕ) (decomp : Fin t → Submodule (spec.BaseField p f) (spec.Space p f)),
      IsAdmissibleC2Decomposition spec p f t decomp ∧
        H = G ⊓ projectiveDecompositionStabilizer decomp := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_3(G)$ (field-extension stabilizers). -/
def IsInAschbacherC3 : Prop :=
  ∃ (r d : ℕ), r.Prime ∧ 1 ≤ d ∧ r * d = spec.dim ∧
    ∃ (j : spec.BaseField p f →+* GaloisField p (r * spec.fieldExponent f))
      (ι : GaloisField p (r * spec.fieldExponent f) →+*
        (spec.Space p f →ₗ[spec.BaseField p f] spec.Space p f)),
      (∀ c v, ι (j c) v = c • v) ∧ H = G ⊓ projectiveExtensionStabilizer ι

/-- Characterization unfolding `Aschbacher.IsInAschbacherC3`. -/
@[grind =] theorem isInAschbacherC3_iff : IsInAschbacherC3 spec p f G H ↔
    ∃ (r d : ℕ), r.Prime ∧ 1 ≤ d ∧ r * d = spec.dim ∧
      ∃ (j : spec.BaseField p f →+* GaloisField p (r * spec.fieldExponent f))
        (ι : GaloisField p (r * spec.fieldExponent f) →+*
          (spec.Space p f →ₗ[spec.BaseField p f] spec.Space p f)),
        (∀ c v, ι (j c) v = c • v) ∧ H = G ⊓ projectiveExtensionStabilizer ι := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_4(G)$ (tensor-product stabilizers with
non-isometric factors of dimensions $n_1, n_2 \ge 2$). -/
def IsInAschbacherC4 : Prop :=
  let K := spec.BaseField p f
  ∃ (n₁ n₂ : ℕ) (φ : spec.Space p f ≃ₗ[K] TensorProduct K (Fin n₁ → K) (Fin n₂ → K)),
    2 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ * n₂ = spec.dim ∧ IsNonisometricTensorDecomposition spec p f n₁ n₂ φ ∧
    H = G ⊓ projectiveTensorProductStabilizer φ

/-- Characterization unfolding `Aschbacher.IsInAschbacherC4`. -/
@[grind =] theorem isInAschbacherC4_iff : IsInAschbacherC4 spec p f G H ↔
    let K := spec.BaseField p f
    ∃ (n₁ n₂ : ℕ) (φ : spec.Space p f ≃ₗ[K] TensorProduct K (Fin n₁ → K) (Fin n₂ → K)),
      2 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ * n₂ = spec.dim ∧ IsNonisometricTensorDecomposition spec p f n₁ n₂ φ ∧
      H = G ⊓ projectiveTensorProductStabilizer φ := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_5(G)$ (prime-index subfield stabilizers
over $K_0 \subset \mathbb{F}_{q^u}$, including $\mathrm{Sp}_n(q), \mathrm{O}^\epsilon_n(q) <
\mathrm{PSU}_n(q)$ at $r = 2$). -/
def IsInAschbacherC5 : Prop :=
  let K := spec.BaseField p f
  ∃ (r e₀ : ℕ) (K₀ : Subfield K) (b : spec.Space p f ≃ₗ[K] spec.Space p f) (μ : Kˣ),
    r.Prime ∧ 1 ≤ e₀ ∧ r * e₀ = spec.fieldExponent f ∧ Nat.card K₀ = p ^ e₀ ∧
    (∀ u v, (∀ i, u i ∈ K₀) → (∀ i, v i ∈ K₀) → (μ : K) * spec.polarPairing p f (b u) (b v) ∈ K₀) ∧
    H = G ⊓ projectiveSubfieldStabilizer b K₀

/-- Characterization unfolding `Aschbacher.IsInAschbacherC5`. -/
@[grind =] theorem isInAschbacherC5_iff : IsInAschbacherC5 spec p f G H ↔
    let K := spec.BaseField p f
    ∃ (r e₀ : ℕ) (K₀ : Subfield K) (b : spec.Space p f ≃ₗ[K] spec.Space p f) (μ : Kˣ),
      r.Prime ∧ 1 ≤ e₀ ∧ r * e₀ = spec.fieldExponent f ∧ Nat.card K₀ = p ^ e₀ ∧
      (∀ u v, (∀ i, u i ∈ K₀) → (∀ i, v i ∈ K₀) →
        (μ : K) * spec.polarPairing p f (b u) (b v) ∈ K₀) ∧
      H = G ⊓ projectiveSubfieldStabilizer b K₀ := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_6(G)$ (normalizers of symplectic-type
$r$-subgroups for a prime $r \ne p$). -/
def IsInAschbacherC6 : Prop :=
  ∃ (r m : ℕ) (R : Subgroup (GL (Fin spec.dim) (spec.BaseField p f))),
    r.Prime ∧ r ≠ p ∧ IsSymplecticTypeRSubgroup r m R ∧
      H = G ⊓ Subgroup.normalizer ((R.map (linearToProjectiveGamma _ _)) : Set _)

/-- Characterization unfolding `Aschbacher.IsInAschbacherC6`. -/
@[grind =] theorem isInAschbacherC6_iff : IsInAschbacherC6 spec p f G H ↔
    ∃ (r m : ℕ) (R : Subgroup (GL (Fin spec.dim) (spec.BaseField p f))),
      r.Prime ∧ r ≠ p ∧ IsSymplecticTypeRSubgroup r m R ∧
        H = G ⊓ Subgroup.normalizer ((R.map (linearToProjectiveGamma _ _)) : Set _) := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_7(G)$ (tensor-induced wreath-product
stabilizers of $V \cong V_1^{\otimes t}$ with $t \ge 2$ and $\dim V_1 \ge 2$, preserving the polar
pairing up to a nonzero scalar). -/
def IsInAschbacherC7 : Prop :=
  let K := spec.BaseField p f
  ∃ (t d : ℕ) (φ : spec.Space p f ≃ₗ[K] ((Fin t → Fin d) → K))
    (κ₀ : (Fin d → K) → (Fin d → K) → K) (μ : Kˣ), 2 ≤ t ∧ 2 ≤ d ∧ d ^ t = spec.dim ∧
    (∀ F₁ F₂ : Fin t → Fin d → K,
      (μ : K) * spec.polarPairing p f (φ.symm (fun idx ↦ ∏ s, F₁ s (idx s)))
        (φ.symm (fun idx ↦ ∏ s, F₂ s (idx s))) = ∏ s : Fin t, κ₀ (F₁ s) (F₂ s)) ∧
    H = G ⊓ projectiveTensorInducedStabilizer φ

/-- Characterization unfolding `Aschbacher.IsInAschbacherC7`. -/
@[grind =] theorem isInAschbacherC7_iff : IsInAschbacherC7 spec p f G H ↔
    let K := spec.BaseField p f
    ∃ (t d : ℕ) (φ : spec.Space p f ≃ₗ[K] ((Fin t → Fin d) → K))
      (κ₀ : (Fin d → K) → (Fin d → K) → K) (μ : Kˣ), 2 ≤ t ∧ 2 ≤ d ∧ d ^ t = spec.dim ∧
      (∀ F₁ F₂ : Fin t → Fin d → K,
        (μ : K) * spec.polarPairing p f (φ.symm (fun idx ↦ ∏ s, F₁ s (idx s)))
          (φ.symm (fun idx ↦ ∏ s, F₂ s (idx s))) = ∏ s : Fin t, κ₀ (F₁ s) (F₂ s)) ∧
      H = G ⊓ projectiveTensorInducedStabilizer φ := Iff.rfl

/-- Membership of $H \le G$ in Aschbacher's $\mathcal{C}_8(G)$ (classical subform stabilizers). -/
def IsInAschbacherC8 : Prop :=
  ∃ S₈, IsC8SubformStabilizer spec p f S₈ ∧ H = G ⊓ S₈

/-- Characterization unfolding `Aschbacher.IsInAschbacherC8`. -/
@[grind =] theorem isInAschbacherC8_iff : IsInAschbacherC8 spec p f G H ↔
    ∃ S₈, IsC8SubformStabilizer spec p f S₈ ∧ H = G ⊓ S₈ := Iff.rfl

end GeometricClasses

/-- Index enumerating Aschbacher's eight geometric subgroup collections
$\mathcal{C}_1, \dots, \mathcal{C}_8$. -/
inductive ClassIndex : Type
  /-- $\mathcal{C}_1$: reducible / parabolic and nondegenerate subspace stabilizers. -/
  | c1Reducible : ClassIndex
  /-- $\mathcal{C}_2$: imprimitive direct-sum decomposition stabilizers. -/
  | c2Imprimitive : ClassIndex
  /-- $\mathcal{C}_3$: prime-degree field-extension semilinear stabilizers. -/
  | c3FieldExtension : ClassIndex
  /-- $\mathcal{C}_4$: tensor-product stabilizers with non-isometric factors. -/
  | c4TensorProduct : ClassIndex
  /-- $\mathcal{C}_5$: prime-index subfield stabilizers modulo scalars. -/
  | c5Subfield : ClassIndex
  /-- $\mathcal{C}_6$: normalizers of symplectic-type $r$-subgroups ($r \ne p$). -/
  | c6SymplecticType : ClassIndex
  /-- $\mathcal{C}_7$: tensor-induced wreath-product stabilizers. -/
  | c7TensorInduced : ClassIndex
  /-- $\mathcal{C}_8$: classical subform stabilizers. -/
  | c8ClassicalSubform : ClassIndex
  deriving DecidableEq, Repr

/-- `ClassIndex` is nontrivial. -/
instance instNontrivialClassIndex : Nontrivial ClassIndex :=
  ⟨⟨.c1Reducible, .c2Imprimitive, by decide⟩⟩

/-- Bundled membership of $H \le G$ in Aschbacher's geometric class $\mathcal{C}_i(G)$. -/
def IsInClass (c : ClassIndex) (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime]
    (G H : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f))) : Prop :=
  match c with
  | .c1Reducible => IsInAschbacherC1 spec p f G H
  | .c2Imprimitive => IsInAschbacherC2 spec p f G H
  | .c3FieldExtension => IsInAschbacherC3 spec p f G H
  | .c4TensorProduct => IsInAschbacherC4 spec p f G H
  | .c5Subfield => IsInAschbacherC5 spec p f G H
  | .c6SymplecticType => IsInAschbacherC6 spec p f G H
  | .c7TensorInduced => IsInAschbacherC7 spec p f G H
  | .c8ClassicalSubform => IsInAschbacherC8 spec p f G H

section IsInClassAndS

variable (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime]
  (G H : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f)))

/-- Simplification of `IsInClass .c1Reducible` to `IsInAschbacherC1`. -/
@[simp, grind =] theorem isInClass_c1Reducible_iff :
    IsInClass .c1Reducible spec p f G H ↔ IsInAschbacherC1 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c2Imprimitive` to `IsInAschbacherC2`. -/
@[simp, grind =] theorem isInClass_c2Imprimitive_iff :
    IsInClass .c2Imprimitive spec p f G H ↔ IsInAschbacherC2 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c3FieldExtension` to `IsInAschbacherC3`. -/
@[simp, grind =] theorem isInClass_c3FieldExtension_iff :
    IsInClass .c3FieldExtension spec p f G H ↔ IsInAschbacherC3 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c4TensorProduct` to `IsInAschbacherC4`. -/
@[simp, grind =] theorem isInClass_c4TensorProduct_iff :
    IsInClass .c4TensorProduct spec p f G H ↔ IsInAschbacherC4 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c5Subfield` to `IsInAschbacherC5`. -/
@[simp, grind =] theorem isInClass_c5Subfield_iff :
    IsInClass .c5Subfield spec p f G H ↔ IsInAschbacherC5 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c6SymplecticType` to `IsInAschbacherC6`. -/
@[simp, grind =] theorem isInClass_c6SymplecticType_iff :
    IsInClass .c6SymplecticType spec p f G H ↔ IsInAschbacherC6 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c7TensorInduced` to `IsInAschbacherC7`. -/
@[simp, grind =] theorem isInClass_c7TensorInduced_iff :
    IsInClass .c7TensorInduced spec p f G H ↔ IsInAschbacherC7 spec p f G H := Iff.rfl

/-- Simplification of `IsInClass .c8ClassicalSubform` to `IsInAschbacherC8`. -/
@[simp, grind =] theorem isInClass_c8ClassicalSubform_iff :
    IsInClass .c8ClassicalSubform spec p f G H ↔ IsInAschbacherC8 spec p f G H := Iff.rfl

/-- Predicate that $R \le \mathrm{GL}_n(K)$ can be conjugated into $K^\times \cdot
\mathrm{GL}_n(K_0)$ for a proper subfield $K_0 < K$. -/
def IsRealizableOverProperSubfield {n : ℕ} {K : Type*} [Field K]
    (R : Subgroup (GL (Fin n) K)) : Prop :=
  ∃ (K₀ : Subfield K) (P : GL (Fin n) K), K₀ ≠ ⊤ ∧
    ∀ g ∈ R, ∃ c : Kˣ, ∀ i j : Fin n, (((c : K) • (P * g * P⁻¹).val) i j) ∈ K₀

/-- Predicate that $S \le \mathrm{P\Gamma L}_n(K)$ preserves a nontrivial tensor decomposition. -/
def PreservesNontrivialTensor {n : ℕ} {K : Type*} [CommRing K]
    (S : Subgroup (ProjectiveGammaLinearGroup n K)) : Prop :=
  ∃ (n₁ n₂ : ℕ) (φ : (Fin n → K) ≃ₗ[K] TensorProduct K (Fin n₁ → K) (Fin n₂ → K)),
    2 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ * n₂ = n ∧ S ≤ projectiveTensorProductStabilizer φ

/-- Residual class $\mathcal{S}(G)$ of irreducible almost simple subgroups $H \le G$ not
containing $G_0$, whose nonabelian simple socle $S = \mathrm{Soc}(H)$ has preimage acting
absolutely irreducibly on $V$ and not realizable over a proper subfield, such that
$H \notin \mathcal{C}_4(G) \cup \mathcal{C}_7(G)$ (following Kleidman–Liebeck §1.2, so twisted
tensor embeddings such as Steinberg's $\mathrm{PGL}_6(\mathbb{F}_{25}) \hookrightarrow
\mathrm{PGU}_{36}(5)$ that preserve no form-compatible $\mathcal{C}_4/\mathcal{C}_7$ tensor
structure lie in $\mathcal{S}(G)$) and $S$ preserves no $\mathcal{C}_8$ subform. -/
def IsInClassS : Prop :=
  let S := (Subgroup.socle H).map H.subtype
  let R := S.comap (linearToProjectiveGamma spec.dim (spec.BaseField p f))
  H ≤ G ∧ ¬ spec.classicalSocleSubgroup p f ≤ H ∧ Group.IsAlmostSimple H ∧
    IsAbsolutelyIrreducibleMatrixSubgroup R ∧ ¬ IsRealizableOverProperSubfield R ∧
    ¬ IsInAschbacherC4 spec p f G H ∧ ¬ IsInAschbacherC7 spec p f G H ∧
    ¬ ∃ S₈, IsC8SubformStabilizer spec p f S₈ ∧ S ≤ S₈

/-- Characterization unfolding `Aschbacher.IsInClassS`. -/
@[grind =] theorem isInClassS_iff : IsInClassS spec p f G H ↔
    let S := (Subgroup.socle H).map H.subtype
    let R := S.comap (linearToProjectiveGamma spec.dim (spec.BaseField p f))
    H ≤ G ∧ ¬ spec.classicalSocleSubgroup p f ≤ H ∧ Group.IsAlmostSimple H ∧
      IsAbsolutelyIrreducibleMatrixSubgroup R ∧ ¬ IsRealizableOverProperSubfield R ∧
      ¬ IsInAschbacherC4 spec p f G H ∧ ¬ IsInAschbacherC7 spec p f G H ∧
      ¬ ∃ S₈, IsC8SubformStabilizer spec p f S₈ ∧ S ≤ S₈ := Iff.rfl

end IsInClassAndS

end Aschbacher
