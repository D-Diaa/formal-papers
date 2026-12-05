module

public import PaperLib.Algebra.NonAssociative.Axial.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce

import Mathlib.Tactic.LinearCombination

/-!
# Jordan-Type Axes, Seress's Lemma, and Hall–Rehren–Shpectorov Identities

The Jordan Peirce bridge for commutative Jordan algebras over fields of characteristic $\ne 2$,
Seress's associativity lemma, and the Hall--Rehren--Shpectorov identities for pairs of primitive
$\mathcal{J}(\eta)$-axes, including projection symmetry, the $3$-dimensional generated subalgebra
$\mathrm{span}_K\{a, b, \sigma\}$, and the dichotomy for $\eta \ne 2^{-1}$.

## Main declarations

- `AxialAlgebra.two_inv_ne_zero`, `AxialAlgebra.two_inv_ne_one`,
  `AxialAlgebra.isPrimitiveAxis_jordanFusionLaw_two_inv_iff`, `AxialAlgebra.seress_lemma`,
  `AxialAlgebra.seress_lemma_jordanFusionLaw`
- `AxialAlgebra.hrsSigma`, `AxialAlgebra.jordanZeroPart`, `AxialAlgebra.jordanEtaPart`,
  `AxialAlgebra.axisProj_symm`, `AxialAlgebra.miyamoto_hrsSigma_left`,
  `AxialAlgebra.miyamoto_hrsSigma_right`, `AxialAlgebra.mul_hrsSigma_left`,
  `AxialAlgebra.mul_hrsSigma_right`, `AxialAlgebra.hrsSigma_mul_self`,
  `AxialAlgebra.mul_mem_span_hrs`, `AxialAlgebra.finrank_span_hrs_le_three`,
  `AxialAlgebra.hrsSubalgebra`, `AxialAlgebra.jordanZeroPart_mul_jordanEtaPart`,
  `AxialAlgebra.hrs_etaPart_annihilator`, `AxialAlgebra.hrs_dichotomy`
-/

public section

namespace AxialAlgebra

/-! ### 3. Jordan Peirce axes and Seress's associativity lemma -/
section JordanBridge
/-- In a field `K` of characteristic $\ne 2$, $2^{-1} \ne 0$. -/
theorem two_inv_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] : (2⁻¹ : K) ≠ 0 :=
  inv_ne_zero (NeZero.ne (2 : K))

/-- In a field `K` of characteristic $\ne 2$, $2^{-1} \ne 1$. -/
theorem two_inv_ne_one {K : Type*} [Field K] [NeZero (2 : K)] : (2⁻¹ : K) ≠ 1 := fun h ↦ by
  have h21 : (2 : K) = 1 :=
    (mul_one (2 : K)).symm.trans ((congrArg (2 * ·) h.symm).trans (mul_inv_cancel₀ (NeZero.ne 2)))
  have h11 : (1 : K) + 1 = 2 := one_add_one_eq_two
  rw [h21] at h11; exact one_ne_zero (by linear_combination h11)

private lemma eigenspace_one_eq_peirceOne {K J : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] (e : J) :
    eigenspace K e 1 = CommJordan.peirceOne K e := by
  ext x; rw [mem_eigenspace_iff, CommJordan.mem_peirceOne_iff, one_smul]

private lemma eigenspace_zero_eq_peirceZero {K J : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] (e : J) :
    eigenspace K e 0 = CommJordan.peirceZero K e := by
  ext x; rw [mem_eigenspace_iff, CommJordan.mem_peirceZero_iff, zero_smul]

/-- In any commutative Jordan `K`-algebra ($\mathrm{char}\, K \ne 2$), a nonzero idempotent `e` has
Peirce decomposition obeying all fusion rules of $\mathcal{J}(2^{-1})$, so `e` is a primitive
$\mathcal{J}(2^{-1})$-axis if and only if $J_1(e) = K e$. -/
theorem isPrimitiveAxis_jordanFusionLaw_two_inv_iff {K J : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    {e : J} (he0 : e ≠ 0) (he : IsIdempotentElem e) :
    IsPrimitiveAxis (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).toFusionLaw e ↔
      CommJordan.peirceOne K e = K ∙ e := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  have hhalf : eigenspace K e (2⁻¹ : K) = CommJordan.peirceHalf K e := by
    ext x; rw [mem_eigenspace_iff, CommJordan.mem_peirceHalf_iff, invOf_eq_inv]
  have h1 := eigenspace_one_eq_peirceOne (K := K) e
  have h0 := eigenspace_zero_eq_peirceZero (K := K) e
  have hsum_eq : eigenspaceSum K e
      (jordanFusionLaw (2⁻¹ : K) two_inv_ne_zero two_inv_ne_one).carrier =
        CommJordan.peirceOne K e ⊔ CommJordan.peirceHalf K e ⊔ CommJordan.peirceZero K e := by
    rw [jordanFusionLaw_carrier, eigenspaceSum_insert, eigenspaceSum_insert,
      eigenspaceSum_singleton, h1, h0, hhalf]; ac_rfl
  refine ⟨fun ha ↦ h1 ▸ ha.eigenspace_one, fun hp1 ↦ isPrimitiveAxis_iff.mpr ⟨by simp, he0, he.eq,
    h1 ▸ hp1, hsum_eq ▸ CommJordan.peirceOne_sup_peirceHalf_sup_peirceZero K he,
    fun μ hμ ν hν x hx y hy ↦ ?_⟩⟩
  simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
  rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
  · simp only [jordanFusionLaw_star_one_one, eigenspaceSum_singleton, h1] at hx hy ⊢
    exact CommJordan.mul_mem_peirceOne K he hx hy
  · simp only [jordanFusionLaw_star_one_zero, eigenspaceSum_empty, Submodule.mem_bot, h1, h0]
      at hx hy ⊢
    exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero K he hx hy
  · simp only [jordanFusionLaw_star_one_eta, eigenspaceSum_singleton, h1, hhalf] at hx hy ⊢
    exact mul_comm x y ▸ CommJordan.mul_mem_peirceHalf_of_mem_peirceOne K he hy hx
  · simp only [jordanFusionLaw_star_zero_one, eigenspaceSum_empty, Submodule.mem_bot, h1, h0]
      at hx hy ⊢
    exact mul_comm x y ▸ CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero K he hy hx
  · simp only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton, h0] at hx hy ⊢
    exact CommJordan.mul_mem_peirceZero K he hx hy
  · simp only [jordanFusionLaw_star_zero_eta, eigenspaceSum_singleton, h0, hhalf] at hx hy ⊢
    exact mul_comm x y ▸ CommJordan.mul_mem_peirceHalf_of_mem_peirceZero K he hy hx
  · simp only [jordanFusionLaw_star_eta_one, eigenspaceSum_singleton, h1, hhalf] at hx hy ⊢
    exact CommJordan.mul_mem_peirceHalf_of_mem_peirceOne K he hx hy
  · simp only [jordanFusionLaw_star_eta_zero, eigenspaceSum_singleton, h0, hhalf] at hx hy ⊢
    exact CommJordan.mul_mem_peirceHalf_of_mem_peirceZero K he hx hy
  · simp only [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton,
      h1, h0, hhalf] at hx hy ⊢
    exact CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf K he hx hy

/-- Seress's associativity lemma: for a primitive $\mathcal{F}$-axis `a` whose fusion law satisfies
$0 \in S$ and $0 \star \mu \subseteq \{\mu\}$ for all $\mu \in S$, one has
$a (x_0 y) = x_0 (a y)$ for every $x_0 \in A_0(a)$ and $y \in A$. -/
theorem seress_lemma {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (h0 : (0 : K) ∈ F.carrier)
    (hstar0 : ∀ μ ∈ F.carrier, F.star 0 μ ⊆ {μ})
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) (y : A) : a * (x₀ * y) = x₀ * (a * y) := by
  refine eigenspaceSum_induction K (motive := fun z ↦ a * (x₀ * z) = x₀ * (a * z))
    (ha.eigenspaceSum_eq_top ▸ Submodule.mem_top)
    (fun μ hμ z hz ↦ ?_) (by simp) (fun _ _ hu hv ↦ by simp only [mul_add, hu, hv])
  have hxz : x₀ * z ∈ eigenspace K a μ := eigenspaceSum_singleton K a μ ▸
    eigenspaceSum_mono K (hstar0 μ hμ) (ha.mul_mem_eigenspaceSum h0 hμ hx₀ hz)
  rw [(mem_eigenspace_iff K).mp hxz, (mem_eigenspace_iff K).mp hz, mul_smul_comm]

/-- Specialization of Seress's lemma to any primitive $\mathcal{J}(\eta)$-axis. -/
theorem seress_lemma_jordanFusionLaw {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {x₀ : A} (hx₀ : x₀ ∈ eigenspace K a 0) (y : A) : a * (x₀ * y) = x₀ * (a * y) :=
  seress_lemma ha (by simp) (fun _ hμ ↦ jordanFusionLaw_star_zero_subset_singleton hη0 hη1 hμ) hx₀ y
end JordanBridge
/-! ### 4. Hall--Rehren--Shpectorov identities for two primitive $\mathcal{J}(\eta)$-axes -/
section HRSDefs
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The Hall--Rehren--Shpectorov element $\sigma = a b - \eta(a + b)$ associated to `a, b : A`. -/
def hrsSigma (η : K) (a b : A) : A := a * b - η • (a + b)

/-- Explicit formula $\sigma = a b - \eta(a + b)$ for `AxialAlgebra.hrsSigma`. -/
theorem hrsSigma_def (η : K) (a b : A) : hrsSigma η a b = a * b - η • (a + b) := by rfl

/-- Symmetry of `AxialAlgebra.hrsSigma` in its two axis arguments: $\sigma(a, b) = \sigma(b, a)$. -/
theorem hrsSigma_comm (η : K) (a b : A) : hrsSigma η a b = hrsSigma η b a := by
  rw [hrsSigma, hrsSigma, mul_comm a b, add_comm a b]
end HRSDefs
section HRSDecomp
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A] {η : K}
private lemma jordan_carrier_diff_one (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    (jordanFusionLaw η hη0 hη1).carrier \ {1} = {0, η} := by
  ext; simp only [jordanFusionLaw_carrier, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; have : (1 : K) ≠ 0 := one_ne_zero; grind

private lemma exists_jordan_decomp {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    ∃ x₀ ∈ eigenspace K a 0, ∃ xη ∈ eigenspace K a η, x = axisProj ha x • a + x₀ + xη := by
  have hmem := sub_axisProj_smul_mem ha x
  rw [jordan_carrier_diff_one hη0 hη1, eigenspaceSum_insert, eigenspaceSum_singleton] at hmem
  obtain ⟨x₀, hx₀, xη, hxη, hsum⟩ := Submodule.mem_sup.mp hmem
  exact ⟨x₀, hx₀, xη, hxη, by linear_combination (norm := abel) -hsum⟩

/-- Uniqueness of the three-part decomposition $x = r a + x_0 + x_\eta$ relative to a primitive
$\mathcal{J}(\eta)$-axis `a`. -/
theorem jordan_decomp_unique {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    {r₁ r₂ : K} {x₀ y₀ xη yη : A} (hx₀ : x₀ ∈ eigenspace K a 0) (hy₀ : y₀ ∈ eigenspace K a 0)
    (hxη : xη ∈ eigenspace K a η) (hyη : yη ∈ eigenspace K a η)
    (heq : r₁ • a + x₀ + xη = r₂ • a + y₀ + yη) : r₁ = r₂ ∧ x₀ = y₀ ∧ xη = yη := by
  have hrest : (y₀ - x₀) + (yη - xη) ∈
      eigenspaceSum K a ((jordanFusionLaw η hη0 hη1).carrier \ {1}) := by
    rw [jordan_carrier_diff_one hη0 hη1, eigenspaceSum_insert, eigenspaceSum_singleton]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ hy₀ hx₀) (Submodule.sub_mem _ hyη hxη)
  have heq' : (r₁ - r₂) • a = (y₀ - x₀) + (yη - xη) := by
    rw [sub_smul]; linear_combination (norm := abel) heq
  have h0a : (r₁ - r₂) • a = 0 := (isCompl_span_axis_eigenspaceSum ha).disjoint.le_bot
    ⟨Submodule.mem_span_singleton.mpr ⟨r₁ - r₂, rfl⟩, heq' ▸ hrest⟩
  have hr : r₁ = r₂ := sub_eq_zero.mp ((smul_eq_zero.mp h0a).resolve_right ha.ne_zero)
  have hrest0 : y₀ - x₀ = -(yη - xη) :=
    eq_neg_of_add_eq_zero_left (by linear_combination (norm := abel) -heq' + h0a)
  have hx0_eq : x₀ = y₀ := (sub_eq_zero.mp <|
    (disjoint_eigenspace (K := K) (a := a) hη0.symm).le_bot
    ⟨Submodule.sub_mem _ hy₀ hx₀, hrest0 ▸ Submodule.neg_mem _ (Submodule.sub_mem _ hyη hxη)⟩).symm
  refine ⟨hr, hx0_eq, ?_⟩; subst hr; subst hx0_eq; linear_combination (norm := abel) heq

/-- The $0$-eigenspace component $x_0 \in A_0(a)$ of `x : A` along `a`. -/
noncomputable def jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) : A :=
  (exists_jordan_decomp ha x).choose

/-- The $\eta$-eigenspace component $x_\eta \in A_\eta(a)$ of `x : A` along `a`. -/
noncomputable def jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) : A :=
  (exists_jordan_decomp ha x).choose_spec.2.choose

/-- The $0$-component `jordanZeroPart ha x` lies in the $0$-eigenspace $A_0(a)$. -/
theorem jordanZeroPart_mem {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanZeroPart ha x ∈ eigenspace K a 0 := (exists_jordan_decomp ha x).choose_spec.1

/-- The $\eta$-component `jordanEtaPart ha x` lies in the $\eta$-eigenspace $A_\eta(a)$. -/
theorem jordanEtaPart_mem {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    jordanEtaPart ha x ∈ eigenspace K a η := (exists_jordan_decomp ha x).choose_spec.2.choose_spec.1

/-- Decomposition $x = \varphi_a(x) a + x_0 + x_\eta$ relative to `a`. -/
theorem eq_axisProj_add_jordanParts {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    x = axisProj ha x • a + jordanZeroPart ha x + jordanEtaPart ha x :=
  (exists_jordan_decomp ha x).choose_spec.2.choose_spec.2
end HRSDecomp
section HRSSpanFinrank
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
private lemma surjective_hrsSpanMap (η : K) (a b : A) :
    ∃ φ : (Fin 3 → K) →ₗ[K] ↥(Submodule.span K ({a, b, hrsSigma η a b} : Set A)),
      Function.Surjective φ := by
  set S := Submodule.span K ({a, b, hrsSigma η a b} : Set A)
  let e₀ : S := ⟨a, Submodule.subset_span (by simp)⟩
  let e₁ : S := ⟨b, Submodule.subset_span (by simp)⟩
  let e₂ : S := ⟨hrsSigma η a b, Submodule.subset_span (by simp)⟩
  let φ : (Fin 3 → K) →ₗ[K] S :=
    { toFun := fun c ↦ c 0 • e₀ + c 1 • e₁ + c 2 • e₂
      map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r f ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]; rfl }
  refine ⟨φ, fun ⟨x, hx⟩ ↦ ?_⟩
  have hmem : x ∈ LinearMap.range (S.subtype.comp φ) := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h ↦ Submodule.smul_mem _ r h) hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by simp [φ, e₀]⟩
    · exact ⟨![0, 1, 0], by simp [φ, e₁]⟩
    · exact ⟨![0, 0, 1], by simp [φ, e₂]⟩
  rcases hmem with ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩

/-- `Submodule.span K {a, b, hrsSigma η a b}` is finite-dimensional over `K`. -/
instance finite_span_hrs (η : K) (a b : A) :
    Module.Finite K ↥(Submodule.span K ({a, b, hrsSigma η a b} : Set A)) := by
  obtain ⟨φ, hφ⟩ := surjective_hrsSpanMap (K := K) η a b
  exact Module.Finite.of_surjective φ hφ

/-- The `K`-span $\mathrm{span}_K\{a, b, \sigma\}$ has dimension at most $3$. -/
theorem finrank_span_hrs_le_three (η : K) (a b : A) :
    Module.finrank K ↥(Submodule.span K ({a, b, hrsSigma η a b} : Set A)) ≤ 3 := by
  obtain ⟨φ, hφ⟩ := surjective_hrsSpanMap (K := K) η a b
  exact (LinearMap.finrank_le_finrank_of_surjective hφ).trans_eq (Module.finrank_fin_fun K)
end HRSSpanFinrank
section HRSTheorems
variable {K A : Type*} [Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A] {η : K}
private lemma hrs_core {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    let b₀ := jordanZeroPart ha b; let bη := jordanEtaPart ha b
    let la := axisProj ha b; let lb := axisProj hb a
    let pa := (1 - η) * la - η; let pb := (1 - η) * lb - η
    a * b = la • a + η • bη ∧ hrsSigma η a b = pa • a - η • b₀ ∧
      miyamoto ha (hrsSigma η a b) = hrsSigma η a b ∧ a * hrsSigma η a b = pa • a ∧
      b₀ * bη = (2⁻¹ - la * η) • bη ∧ la * (pa - pb) = 0 ∧
      -(η • (b₀ * b₀)) = pb • b₀ ∧ (pa * η - η * (2⁻¹ - la * η)) • bη = pb • bη := by
  set b₀ := jordanZeroPart ha b; set bη := jordanEtaPart ha b
  set la := axisProj ha b; set lb := axisProj hb a
  set pa := (1 - η) * la - η; set pb := (1 - η) * lb - η
  have hb₀ := jordanZeroPart_mem ha b; have hbη := jordanEtaPart_mem ha b
  have hb_eq : b = la • a + b₀ + bη := eq_axisProj_add_jordanParts ha b
  have hab₀ : a * b₀ = 0 := by have h := (mem_eigenspace_iff K).mp hb₀; rwa [zero_smul] at h
  have habη : a * bη = η • bη := (mem_eigenspace_iff K).mp hbη
  have hab : a * b = la • a + η • bη := by
    nth_rw 1 [hb_eq]; rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, hab₀, habη, add_zero]
  have hsig : hrsSigma η a b = pa • a - η • b₀ := by
    rw [hrsSigma, hab]; nth_rw 1 [hb_eq]; dsimp only [pa]; module
  have hmiy : miyamoto ha (hrsSigma η a b) = hrsSigma η a b :=
    miyamoto_apply_of_mem_posSubspace ha (by
      rw [hsig, posSubspace_def]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ pa (mem_eigenspaceSum_of_mem K (by simp) ha.self_mem_eigenspace_one))
        (Submodule.smul_mem _ η (mem_eigenspaceSum_of_mem K (by simp) hb₀)))
  have hasig : a * hrsSigma η a b = pa • a := by
    rw [hsig, mul_sub, mul_smul_comm, ha.mul_self, mul_smul_comm, hab₀, smul_zero, sub_zero]
  have hbsig : b * hrsSigma η a b = pb • b := by
    set a₀ := jordanZeroPart hb a
    have ha_eq : a = lb • b + a₀ + jordanEtaPart hb a := eq_axisProj_add_jordanParts hb a
    have hba₀ : b * a₀ = 0 := by
      have h := (mem_eigenspace_iff K).mp (jordanZeroPart_mem hb a); rwa [zero_smul] at h
    have hba : b * a = lb • b + η • jordanEtaPart hb a := by
      nth_rw 1 [ha_eq]; rw [mul_add, mul_add, mul_smul_comm, hb.mul_self, hba₀,
        (mem_eigenspace_iff K).mp (jordanEtaPart_mem hb a), add_zero]
    have hsig_b : hrsSigma η a b = pb • b - η • a₀ := by
      rw [hrsSigma_comm η a b, hrsSigma, hba]; nth_rw 2 [ha_eq]; dsimp only [pb]; module
    rw [hsig_b, mul_sub, mul_smul_comm, hb.mul_self, mul_smul_comm, hba₀, smul_zero, sub_zero]
  have hb_sq : (la • a + b₀ + bη) * (la • a + b₀ + bη) = la • a + b₀ + bη := hb_eq ▸ hb.mul_self
  have hb₀_sq_mem : b₀ * b₀ ∈ eigenspace K a 0 := by
    simpa only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton] using
      ha.mul_mem_eigenspaceSum (by simp) (by simp) hb₀ hb₀
  have hbη_sq_mem : bη * bη ∈ eigenspace K a 1 ⊔ eigenspace K a 0 := by
    simpa only [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton] using
      ha.mul_mem_eigenspaceSum (by simp) (by simp) hbη hbη
  have hb₀bη_mem : b₀ * bη ∈ eigenspace K a η := by
    simpa only [jordanFusionLaw_star_zero_eta, eigenspaceSum_singleton] using
      ha.mul_mem_eigenspaceSum (by simp) (by simp) hb₀ hbη
  obtain ⟨u₁, hu₁, u₀, hu₀, hbη_sq_eq⟩ := Submodule.mem_sup.mp hbη_sq_mem
  rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hu₁; obtain ⟨r₁, rfl⟩ := hu₁
  have hb₀_a : b₀ * a = 0 := mul_comm b₀ a ▸ hab₀
  have hbη_a : bη * a = η • bη := mul_comm bη a ▸ habη
  have : IsScalarTower K A A :=
    ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  have hexpand : (la • a + b₀ + bη) * (la • a + b₀ + bη) =
      (la * la + r₁) • a + (b₀ * b₀ + u₀) + ((2 * la * η) • bη + (2 : K) • (b₀ * bη)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self, hab₀, hb₀_a, habη,
      hbη_a, mul_comm bη b₀, ← hbη_sq_eq, smul_zero, add_zero, zero_add, smul_smul]; module
  rw [hexpand] at hb_sq
  have huniq_sq := jordan_decomp_unique ha (Submodule.add_mem _ hb₀_sq_mem hu₀) hb₀
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hbη) (Submodule.smul_mem _ _ hb₀bη_mem)) hbη hb_sq
  have hb₀bη : b₀ * bη = (2⁻¹ - la * η) • bη := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hsmul := congrArg ((2⁻¹ : K) • ·)
      (by linear_combination (norm := module) huniq_sq.2.2 :
        (2 : K) • (b₀ * bη) = (1 - 2 * la * η) • bη)
    simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at hsmul
    rw [hsmul, show (2⁻¹ : K) * (1 - 2 * la * η) = 2⁻¹ - la * η by field_simp]
  have hbsig_lhs : b * hrsSigma η a b =
      (la * pa) • a + (-(η • (b₀ * b₀))) + (pa * η - η * (2⁻¹ - la * η)) • bη := by
    nth_rw 1 [hb_eq]; rw [hsig]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ha.mul_self,
      hab₀, hb₀_a, hbη_a, mul_comm bη b₀ ▸ hb₀bη, smul_zero]; module
  have hbsig_rhs : pb • b = (pb * la) • a + pb • b₀ + pb • bη := by nth_rw 1 [hb_eq]; module
  rw [hbsig_lhs, hbsig_rhs] at hbsig
  have huniq_sig := jordan_decomp_unique ha
    (Submodule.neg_mem _ (Submodule.smul_mem _ η hb₀_sq_mem)) (Submodule.smul_mem _ pb hb₀)
    (Submodule.smul_mem _ _ hbη) (Submodule.smul_mem _ pb hbη) hbsig
  exact ⟨hab, hsig, hmiy, hasig, hb₀bη, by linear_combination huniq_sig.1,
    huniq_sig.2.1, huniq_sig.2.2⟩

/-- Hall--Rehren--Shpectorov projection symmetry $\varphi_a(b) = \varphi_b(a)$ for any two
primitive $\mathcal{J}(\eta)$-axes `a` and `b`. -/
theorem axisProj_symm {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    axisProj ha b = axisProj hb a := by
  set la := axisProj ha b; set lb := axisProj hb a
  set pa := (1 - η) * la - η; set pb := (1 - η) * lb - η
  have hp : pa = pb := by
    by_contra hne
    have hla : la = 0 := (mul_eq_zero.mp (hrs_core ha hb).2.2.2.2.2.1).resolve_right
      (sub_ne_zero.mpr hne)
    have hlb : lb = 0 := (mul_eq_zero.mp (hrs_core hb ha).2.2.2.2.2.1).resolve_right
      (sub_ne_zero.mpr (Ne.symm hne))
    apply hne; dsimp only [pa, pb]; rw [hla, hlb]
  have hl : (1 - η) * (la - lb) = 0 := by dsimp only [pa, pb] at hp; linear_combination hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left (sub_ne_zero.mpr hη1.symm))

/-- Explicit decomposition $\sigma = \pi a - \eta b_0$ with
$\pi = (1 - \eta)\varphi_a(b) - \eta$. -/
theorem hrsSigma_eq_sub_jordanZeroPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    hrsSigma η a b = ((1 - η) * axisProj ha b - η) • a - η • jordanZeroPart ha b :=
  (hrs_core ha hb).2.1

/-- Miyamoto invariance $\tau_a(\sigma) = \sigma$. -/
theorem miyamoto_hrsSigma_left {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    miyamoto ha (hrsSigma η a b) = hrsSigma η a b := (hrs_core ha hb).2.2.1

/-- Miyamoto invariance $\tau_b(\sigma) = \sigma$. -/
theorem miyamoto_hrsSigma_right {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    miyamoto hb (hrsSigma η a b) = hrsSigma η a b := hrsSigma_comm η a b ▸ (hrs_core hb ha).2.2.1

/-- Multiplication identity $a \sigma = \pi a$ with $\pi = (1 - \eta)\varphi_a(b) - \eta$. -/
theorem mul_hrsSigma_left {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    a * hrsSigma η a b = ((1 - η) * axisProj ha b - η) • a := (hrs_core ha hb).2.2.2.1

/-- Multiplication identity $b \sigma = \pi b$ with $\pi = (1 - \eta)\varphi_a(b) - \eta$. -/
theorem mul_hrsSigma_right {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    b * hrsSigma η a b = ((1 - η) * axisProj ha b - η) • b := by
  rw [hrsSigma_comm η a b, axisProj_symm ha hb]; exact (hrs_core hb ha).2.2.2.1

/-- Multiplication identity $\sigma^2 = \pi \sigma$ with $\pi = (1 - \eta)\varphi_a(b) - \eta$. -/
theorem hrsSigma_mul_self {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    hrsSigma η a b * hrsSigma η a b = ((1 - η) * axisProj ha b - η) • hrsSigma η a b := by
  obtain ⟨-, hsig, -, -, -, -, hb0_sq, -⟩ := hrs_core ha hb
  rw [← axisProj_symm ha hb] at hb0_sq
  set p := (1 - η) * axisProj ha b - η; set b₀ := jordanZeroPart ha b
  have hab₀ : a * b₀ = 0 := by
    have h := (mem_eigenspace_iff K).mp (jordanZeroPart_mem ha b); rwa [zero_smul] at h
  have hneg_sq : (η • b₀) * (η • b₀) = -(p • (η • b₀)) := by
    rw [mul_smul_comm, mul_comm (η • b₀), mul_smul_comm, ← neg_neg (η • (b₀ * b₀)), hb0_sq,
      smul_neg, smul_comm]
  rw [hsig, sub_mul, mul_sub, mul_sub, hneg_sq, mul_comm (p • a) (η • b₀)]
  simp only [mul_smul_comm, mul_comm (p • a) a, mul_comm (η • b₀) a, ha.mul_self, hab₀,
    smul_zero, sub_zero, zero_sub, smul_smul]; module

/-- The subspace $\mathrm{span}_K\{a, b, \sigma\}$ generated by two primitive
$\mathcal{J}(\eta)$-axes is closed under multiplication. -/
theorem mul_mem_span_hrs {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b)
    {x y : A} (hx : x ∈ Submodule.span K ({a, b, hrsSigma η a b} : Set A))
    (hy : y ∈ Submodule.span K ({a, b, hrsSigma η a b} : Set A)) :
    x * y ∈ Submodule.span K ({a, b, hrsSigma η a b} : Set A) := by
  set S := Submodule.span K ({a, b, hrsSigma η a b} : Set A)
  have haS : a ∈ S := Submodule.subset_span (by simp)
  have hbS : b ∈ S := Submodule.subset_span (by simp)
  have hsigS : hrsSigma η a b ∈ S := Submodule.subset_span (by simp)
  have habS : a * b ∈ S := (show a * b = hrsSigma η a b + η • a + η • b by rw [hrsSigma]; module) ▸
    Submodule.add_mem _ (Submodule.add_mem _ hsigS (Submodule.smul_mem _ η haS))
      (Submodule.smul_mem _ η hbS)
  refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ S) (fun u hu ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [mul_comm, mul_smul_comm, mul_comm]; exact Submodule.smul_mem _ r h) hx
  refine Submodule.span_induction (p := fun v _ ↦ u * v ∈ S) (fun v hv ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · rw [ha.mul_self]; exact haS
  · exact habS
  · rw [mul_hrsSigma_left ha hb]; exact Submodule.smul_mem _ _ haS
  · rw [mul_comm]; exact habS
  · rw [hb.mul_self]; exact hbS
  · rw [mul_hrsSigma_right ha hb]; exact Submodule.smul_mem _ _ hbS
  · rw [mul_comm, mul_hrsSigma_left ha hb]; exact Submodule.smul_mem _ _ haS
  · rw [mul_comm, mul_hrsSigma_right ha hb]; exact Submodule.smul_mem _ _ hbS
  · rw [hrsSigma_mul_self ha hb]; exact Submodule.smul_mem _ _ hsigS

/-- Bundled $K$-subalgebra $\mathrm{span}_K\{a, b, \sigma\}$ generated by two primitive
$\mathcal{J}(\eta)$-axes. -/
def hrsSubalgebra {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) : NonUnitalSubalgebra K A :=
  (Submodule.span K ({a, b, hrsSigma η a b} : Set A)).toNonUnitalSubalgebra
    fun _ _ hx hy ↦ mul_mem_span_hrs ha hb hx hy

/-- Membership characterization for `AxialAlgebra.hrsSubalgebra`. -/
@[simp, grind =] theorem mem_hrsSubalgebra_iff {hη0 : η ≠ 0} {hη1 : η ≠ 1}
    {a b x : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    x ∈ hrsSubalgebra ha hb ↔ x ∈ Submodule.span K ({a, b, hrsSigma η a b} : Set A) := Iff.rfl

/-- Eigenvalue action $b_0 b_\eta = (2^{-1} - \lambda \eta) b_\eta$ of the $0$-component on the
$\eta$-component of a second primitive $\mathcal{J}(\eta)$-axis `b`. -/
theorem jordanZeroPart_mul_jordanEtaPart {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    jordanZeroPart ha b * jordanEtaPart ha b =
      (2⁻¹ - axisProj ha b * η) • jordanEtaPart ha b := (hrs_core ha hb).2.2.2.2.1

/-- Annihilation identity $(2\eta - 1)(\lambda - 2^{-1}\eta) b_\eta = 0$ for two primitive
$\mathcal{J}(\eta)$-axes `a` and `b`. -/
theorem hrs_etaPart_annihilator {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) :
    ((2 * η - 1) * (axisProj ha b - 2⁻¹ * η)) • jordanEtaPart ha b = 0 := by
  have heq := (hrs_core ha hb).2.2.2.2.2.2.2; rw [← axisProj_symm ha hb] at heq
  set l := axisProj ha b; set p := (1 - η) * l - η; set bη := jordanEtaPart ha b
  have hsub : (p * η - η * (2⁻¹ - l * η) - p) • bη = 0 := by rw [sub_smul, heq, sub_self]
  have hsc : p * η - η * (2⁻¹ - l * η) - p = (2 * η - 1) * (l - 2⁻¹ * η) := by
    dsimp only [p]; have : (2 : K) ≠ 0 := NeZero.ne (2 : K); field_simp; ring
  rwa [hsc] at hsub

/-- Hall--Rehren--Shpectorov dichotomy for distinct primitive $\mathcal{J}(\eta)$-axes when
$\eta \ne 2^{-1}$: either $a b = 0$ ($\lambda = 0$ and $b_\eta = 0$), or $\lambda = 2^{-1}\eta$ and
$c = \tau_a(b) = \tau_b(a) = a + b - 2\eta^{-1} a b$ is a primitive $\mathcal{J}(\eta)$-axis
satisfying $a b = 2^{-1}\eta(a + b - c)$. -/
theorem hrs_dichotomy {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b)
    (hab_ne : a ≠ b) (hη_half : η ≠ 2⁻¹) :
    (a * b = 0 ∧ axisProj ha b = 0 ∧ jordanEtaPart ha b = 0) ∨
      (axisProj ha b = 2⁻¹ * η ∧ miyamoto ha b = miyamoto hb a ∧
        miyamoto ha b = a + b - (2 * η⁻¹) • (a * b) ∧
        IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw (miyamoto ha b) ∧
        a * b = (2⁻¹ * η) • (a + b - miyamoto ha b)) := by
  set b₀ := jordanZeroPart ha b; set bη := jordanEtaPart ha b; set l := axisProj ha b
  have hb₀ := jordanZeroPart_mem ha b
  have hb_eq : b = l • a + b₀ + bη := eq_axisProj_add_jordanParts ha b
  have hab : a * b = l • a + η • bη := (hrs_core ha hb).1
  by_cases hbη0 : bη = 0
  · left
    have hb_eq0 : b = l • a + b₀ := by rw [hb_eq, hbη0, add_zero]
    have hab₀ : a * b₀ = 0 := by have h := (mem_eigenspace_iff K).mp hb₀; rwa [zero_smul] at h
    have hb₀_sq_mem : b₀ * b₀ ∈ eigenspace K a 0 := by
      simpa only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton] using
        ha.mul_mem_eigenspaceSum (by simp) (by simp) hb₀ hb₀
    have hb_sq : (l * l) • a + b₀ * b₀ + 0 = l • a + b₀ + 0 := by
      have hb2 : (l • a + b₀) * (l • a + b₀) = l • a + b₀ := hb_eq0 ▸ hb.mul_self
      rw [add_zero, add_zero, ← hb2, add_mul, mul_add, mul_add, mul_comm (l • a) b₀]
      simp only [mul_smul_comm, mul_comm (l • a) a, mul_comm b₀ a, ha.mul_self, hab₀,
        smul_zero, add_zero, zero_add, smul_smul]
    have hl_sq : l * l = l :=
      (jordan_decomp_unique ha hb₀_sq_mem hb₀ (Submodule.zero_mem _) (Submodule.zero_mem _) hb_sq).1
    rcases (mul_eq_zero.mp (by linear_combination hl_sq : l * (l - 1) = 0)).imp id sub_eq_zero.mp
      with hl0 | hl1
    · exact ⟨by rw [hab, hl0, hbη0, zero_smul, smul_zero, add_zero], hl0, hbη0⟩
    · exfalso
      have ha_b1 : a ∈ eigenspace K b 1 := (mem_eigenspace_iff K).mpr
        (by rw [mul_comm, hab, hl1, hbη0, smul_zero, add_zero])
      rw [hb.eigenspace_one, Submodule.mem_span_singleton] at ha_b1; obtain ⟨c, hc⟩ := ha_b1
      have hc_idemp : (c * c - c) • b = 0 := by
        have hcb : (c * c) • b = c • b := by
          calc (c * c) • b = (c • b) * (c • b) := by
                rw [mul_smul_comm, mul_comm (c • b) b, mul_smul_comm, hb.mul_self, smul_smul]
            _ = c • b := by rw [hc, ha.mul_self, ← hc]
        rw [sub_smul, hcb, sub_self]
      have hcc : c * (c - 1) = 0 := by
        linear_combination (smul_eq_zero.mp hc_idemp).resolve_right hb.ne_zero
      have hc1 : c = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp hcc).resolve_left
        fun hc0 ↦ ha.ne_zero (by rw [← hc, hc0, zero_smul])
      rw [hc1, one_smul] at hc; exact hab_ne hc.symm
  · right
    have hsc0 := (smul_eq_zero.mp (hrs_etaPart_annihilator ha hb)).resolve_right hbη0
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hl_val : l = 2⁻¹ * η := sub_eq_zero.mp <| (mul_eq_zero.mp hsc0).resolve_left fun h0 ↦
      hη_half <| mul_left_cancel₀ h2 (by rw [mul_inv_cancel₀ h2]; linear_combination h0)
    have hmiy_formula : ∀ {u v : A}
        (hu : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw u)
        (hv : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw v),
        axisProj hu v = 2⁻¹ * η → miyamoto hu v = u + v - (2 * η⁻¹) • (u * v) := by
      intro u v hu hv hproj
      have hv_eq : v = (2⁻¹ * η) • u + jordanZeroPart hu v + jordanEtaPart hu v :=
        hproj ▸ eq_axisProj_add_jordanParts hu v
      have huv : u * v = (2⁻¹ * η) • u + η • jordanEtaPart hu v := hproj ▸ (hrs_core hu hv).1
      have hmiy_v : miyamoto hu v = (2⁻¹ * η) • u + jordanZeroPart hu v - jordanEtaPart hu v := by
        have hpos1 : u ∈ posSubspace (jordanFusionLaw η hη0 hη1) u := by
          rw [posSubspace_def]
          exact mem_eigenspaceSum_of_mem K (by simp) hu.self_mem_eigenspace_one
        have hpos0 : jordanZeroPart hu v ∈ posSubspace (jordanFusionLaw η hη0 hη1) u := by
          rw [posSubspace_def]; exact mem_eigenspaceSum_of_mem K (by simp) (jordanZeroPart_mem hu v)
        have hnegη : jordanEtaPart hu v ∈ negSubspace (jordanFusionLaw η hη0 hη1) u := by
          rw [negSubspace_def]; exact mem_eigenspaceSum_of_mem K (by simp) (jordanEtaPart_mem hu v)
        nth_rw 1 [hv_eq]
        rw [map_add, map_add, map_smul, miyamoto_apply_of_mem_posSubspace hu hpos1,
          miyamoto_apply_of_mem_posSubspace hu hpos0, miyamoto_apply_of_mem_negSubspace hu hnegη,
          sub_eq_add_neg]
      calc miyamoto hu v = (2⁻¹ * η) • u + jordanZeroPart hu v - jordanEtaPart hu v := hmiy_v
        _ = u + ((2⁻¹ * η) • u + jordanZeroPart hu v + jordanEtaPart hu v) -
              (2 * η⁻¹) • ((2⁻¹ * η) • u + η • jordanEtaPart hu v) := by
            rw [smul_add, smul_smul, smul_smul, show (2 * η⁻¹) * (2⁻¹ * η) = 1 by field_simp,
              show (2 * η⁻¹) * η = 2 by field_simp, one_smul]; module
        _ = u + v - (2 * η⁻¹) • (u * v) := by rw [← hv_eq, ← huv]
    have hmiy_ab := hmiy_formula ha hb hl_val
    have hmiy_ba := hmiy_formula hb ha ((axisProj_symm ha hb).symm.trans hl_val)
    refine ⟨hl_val, by rw [hmiy_ab, hmiy_ba, add_comm a b, mul_comm a b],
      hmiy_ab, ha.miyamoto hb, ?_⟩
    rw [hmiy_ab, show a + b - (a + b - (2 * η⁻¹) • (a * b)) = (2 * η⁻¹) • (a * b) by abel,
      smul_smul, show (2⁻¹ * η) * (2 * η⁻¹) = 1 by field_simp, one_smul]
end HRSTheorems

end AxialAlgebra
