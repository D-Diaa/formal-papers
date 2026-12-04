module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPullbackBase
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Garrett--Böcherer Pullback Test Vectors and Nonvanishing Criteria

Building on the diagonal pullback homomorphism `pullTestDiagPullback` from `SiegelPullbackBase`,
this module develops the Böcherer--Garrett inner-product pairing against elliptic eigenforms,
explicit test-matrix selection for negative fundamental discriminants coprime to $2 M N \ell$,
and congruence-ideal transfer from mod-$\mathfrak{p}$ / mod-$\ell$ pullback nonvanishing.

## Main Definitions

- `pullTestTensorToBiQExp`: canonical injective $K$-linear embedding
  $V_1 \otimes_K V_2 \hookrightarrow \mathrm{PullTestBiQExp}\,K$.
- `pullTestProdPairing`: product Petersson bilinear pairing
  $\langle \cdot, \cdot \rangle_{1 \times 2}$ on $V_1 \otimes_K V_2$.
- `PullTestIsNegFundDisc`, `PullTestIsPrimitiveMat`, `pullTestMatrix`: negative fundamental
  discriminants, primitive half-integral matrices, and explicit test-matrix construction.

## Main Results

- `pullTest_tensorToBiQExp_injective`, `pullTest_ortho_of_selfAdjoint_ne_eigenval`,
  `pullTest_bochererGarrett_pairing`, `pullTest_bochererGarrett_coeff_expansion`, and
  `pullTest_bochererGarrett_nonvanishing_iff`: Böcherer--Garrett orthogonal eigenform pairing
  extraction, Fourier expansion, and pullback nonvanishing criterion.
- `pullTest_isPrimitiveMat_of_negFundDisc`, `pullTest_select_testMatrix_maassLift`, and
  `pullTest_exists_testMatrix_of_pullback_unit`: automatic primitivity for negative fundamental
  discriminants and explicit mod-$\ell$ unit test-matrix selection coprime to $2 M N \ell$.
- `pullTest_congruence_ideal_transfer` and `pullTest_hecke_congruence_zmod`: congruence-ideal
  and Hecke eigenvalue congruence transfer from pullback nonvanishing.
- `pullTest_ground_ell11_m2` and `pullTest_ground_bochererGarrett_mod11`: zero-hypothesis ground
  realizations at $\ell = 11$, $m = 2$, followed by a $4$-way sharpness suite.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped TensorProduct
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

/-! ### 1. Böcherer--Garrett Inner-Product Pairing and Elliptic Eigenform Projection -/

section BochererGarrettPairing

variable {K : Type*} [Field K]

/-- Canonical $K$-linear embedding $V_1 \otimes_K V_2 \to \mathrm{PullTestBiQExp}\,K$ sending
$f \otimes g \mapsto \mathrm{pullTestTensor}\,f\,g$. -/
@[expose]
def pullTestTensorToBiQExp (V₁ V₂ : Submodule K (PowerSeries K)) :
    (V₁ ⊗[K] V₂) →ₗ[K] PullTestBiQExp K :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦ pullTestTensor f.1 g.1
          map_add' := fun g₁ g₂ ↦ pullTest_tensor_add_right f.1 g₁.1 g₂.1
          map_smul' := fun c g ↦ pullTest_tensor_smul_right c f.1 g.1 }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g; exact pullTest_tensor_add_left f₁.1 f₂.1 g.1
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro g; exact pullTest_tensor_smul_left c f.1 g.1 }

@[simp]
theorem pullTest_tensorToBiQExp_tmul (V₁ V₂ : Submodule K (PowerSeries K))
    (f : V₁) (g : V₂) :
    pullTestTensorToBiQExp V₁ V₂ (f ⊗ₜ[K] g) = pullTestTensor f.1 g.1 := rfl

/-- **Injectivity of the Elliptic Tensor Embedding**: over any field $K$, the natural map
$V_1 \otimes_K V_2 \to \mathrm{PullTestBiQExp}\,K$ is injective. -/
theorem pullTest_tensorToBiQExp_injective (V₁ V₂ : Submodule K (PowerSeries K)) :
    Function.Injective (pullTestTensorToBiQExp V₁ V₂) := by
  classical
  rw [injective_iff_map_eq_zero]
  let b₁ := Module.Basis.ofVectorSpace K V₁
  have hexp : ∀ x : V₁ ⊗[K] V₂,
      ∃ (t : Finset _) (v : _ → V₂), x = ∑ i ∈ t, b₁ i ⊗ₜ[K] v i := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul f g =>
      refine ⟨(b₁.repr f).support, fun i ↦ b₁.repr f i • g, ?_⟩
      have hf : ∑ i ∈ (b₁.repr f).support, b₁.repr f i • b₁ i = f := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b₁.linearCombination_repr f
      conv_lhs => rw [← hf]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul]
    | add x y ihx ihy =>
      rcases ihx with ⟨tx, vx, rfl⟩
      rcases ihy with ⟨ty, vy, rfl⟩
      refine ⟨tx ∪ ty,
        fun i ↦ (if i ∈ tx then vx i else 0) + (if i ∈ ty then vy i else 0), ?_⟩
      have hx : ∑ i ∈ tx, b₁ i ⊗ₜ[K] vx i =
          ∑ i ∈ tx ∪ ty, b₁ i ⊗ₜ[K] (if i ∈ tx then vx i else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi; simp [hi]
      have hy : ∑ i ∈ ty, b₁ i ⊗ₜ[K] vy i =
          ∑ i ∈ tx ∪ ty, b₁ i ⊗ₜ[K] (if i ∈ ty then vy i else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi; simp [hi]
      rw [hx, hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (TensorProduct.tmul_add _ _ _).symm
  intro x hx
  rcases hexp x with ⟨t, v, rfl⟩
  have hv0 : ∀ i ∈ t, v i = 0 := by
    have hcoeff : ∀ (n₂ : ℕ) (i : _), i ∈ t → PowerSeries.coeff n₂ (v i).1 = 0 := by
      intro n₂
      have hcomb : ∑ i ∈ t, (PowerSeries.coeff n₂ (v i).1) • b₁ i = 0 := by
        apply Subtype.ext; ext n₁
        rw [ZeroMemClass.coe_zero, map_zero, Submodule.coe_sum, map_sum]
        have hxn := congrArg (fun A : PullTestBiQExp K ↦ A.coeff n₁ n₂) hx
        rw [map_sum, pullTest_coeff_sum, pullTest_coeff_zero] at hxn
        simpa [pullTest_tensorToBiQExp_tmul, pullTest_coeff_tensor, mul_comm] using hxn
      exact linearIndependent_iff'.mp b₁.linearIndependent t _ hcomb
    intro i hi
    apply Subtype.ext; ext n₂
    rw [ZeroMemClass.coe_zero, map_zero]
    exact hcoeff n₂ i hi
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hv0 i hi, TensorProduct.tmul_zero]

/-- Product bilinear pairing $\langle \cdot, \cdot \rangle_{1 \times 2}$ on $V_1 \otimes_K V_2$
induced by Petersson bilinear pairings $B_1$ on $V_1$ and $B_2$ on $V_2$. -/
@[expose]
def pullTestProdPairing {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (B₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (B₂ : V₂ →ₗ[K] V₂ →ₗ[K] K) :
    (V₁ ⊗[K] V₂) →ₗ[K] (V₁ ⊗[K] V₂) →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun f₁ ↦
        { toFun := fun g₁ ↦
            TensorProduct.lift
              { toFun := fun f₂ ↦
                  { toFun := fun g₂ ↦ B₁ f₁ f₂ * B₂ g₁ g₂
                    map_add' := fun a b ↦ by simp [mul_add]
                    map_smul' := fun c a ↦ by simp; ring }
                map_add' := fun a b ↦ by apply LinearMap.ext; intro g₂; simp [add_mul]
                map_smul' := fun c a ↦ by apply LinearMap.ext; intro g₂; simp [mul_assoc] }
          map_add' := fun g₁ g₁' ↦ by
            apply TensorProduct.ext'; intro f₂ g₂; simp [mul_add]
          map_smul' := fun c g₁ ↦ by
            apply TensorProduct.ext'; intro f₂ g₂; simp; ring }
      map_add' := fun f₁ f₁' ↦ by
        apply LinearMap.ext; intro g₁
        apply TensorProduct.ext'; intro f₂ g₂; simp [add_mul]
      map_smul' := fun c f₁ ↦ by
        apply LinearMap.ext; intro g₁
        apply TensorProduct.ext'; intro f₂ g₂; simp [mul_assoc] }

@[simp]
theorem pullTest_prodPairing_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (B₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (B₂ : V₂ →ₗ[K] V₂ →ₗ[K] K)
    (f₁ f₂ : V₁) (g₁ g₂ : V₂) :
    pullTestProdPairing B₁ B₂ (f₁ ⊗ₜ[K] g₁) (f₂ ⊗ₜ[K] g₂) =
      B₁ f₁ f₂ * B₂ g₁ g₂ := rfl

/-- Self-adjointness of a Hecke operator $T$ with respect to a Petersson pairing $B$ forces
eigenvectors with distinct eigenvalues to be orthogonal. -/
theorem pullTest_ortho_of_selfAdjoint_ne_eigenval {V : Type*} [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {T : V →ₗ[K] V}
    (hsa : ∀ u v : V, B (T u) v = B u (T v))
    {u v : V} {lam mu : K} (hu : T u = lam • u) (hv : T v = mu • v) (hne : lam ≠ mu) :
    B u v = 0 := by
  have h1 : lam * B u v = mu * B u v := by
    calc lam * B u v = B (lam • u) v := by simp
      _ = B (T u) v := by rw [hu]
      _ = B u (T v) := hsa u v
      _ = B u (mu • v) := by rw [hv]
      _ = mu * B u v := by simp
  have h2 : (lam - mu) * B u v = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-- **Böcherer--Garrett Orthogonal Eigenform Pairing Formula**: for orthogonal families
$(f_i)_{i \in s_1}$ and $(g_j)_{j \in s_2}$ and a tensor decomposition
$\Phi = \sum_{i, j} c_{i, j} (f_i \otimes g_j)$, the product Petersson pairing extracts
$$\langle \Phi, f_{i_0} \otimes g_{j_0} \rangle_{1 \times 2} =
c_{i_0, j_0} \langle f_{i_0}, f_{i_0} \rangle_1 \langle g_{j_0}, g_{j_0} \rangle_2.$$ -/
theorem pullTest_bochererGarrett_pairing {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {ι κ : Type*}
    (B₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (B₂ : V₂ →ₗ[K] V₂ →ₗ[K] K)
    {s₁ : Finset ι} {s₂ : Finset κ} {f : ι → V₁} {g : κ → V₂}
    (hortho₁ : ∀ i ∈ s₁, ∀ i' ∈ s₁, i ≠ i' → B₁ (f i) (f i') = 0)
    (hortho₂ : ∀ j ∈ s₂, ∀ j' ∈ s₂, j ≠ j' → B₂ (g j) (g j') = 0)
    (c : ι → κ → K) {i₀ : ι} (hi₀ : i₀ ∈ s₁) {j₀ : κ} (hj₀ : j₀ ∈ s₂) :
    pullTestProdPairing B₁ B₂
        (∑ i ∈ s₁, ∑ j ∈ s₂, c i j • (f i ⊗ₜ[K] g j)) (f i₀ ⊗ₜ[K] g j₀) =
      c i₀ j₀ * B₁ (f i₀) (f i₀) * B₂ (g j₀) (g j₀) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pullTest_prodPairing_tmul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · ring
    · intro j hj hne; rw [hortho₂ j hj j₀ hj₀ hne, mul_zero, mul_zero]
    · intro h; exact absurd hj₀ h
  · intro i hi hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hortho₁ i hi i₀ hi₀ hne, zero_mul, mul_zero]
  · intro h; exact absurd hi₀ h

/-- **Böcherer--Garrett Fourier Coefficient Expansion**: when $\mathrm{pullback}(F)$ lies in
$V_1 \otimes_K V_2$ and is expanded in an orthogonal eigenbasis of nonzero Petersson norms,
$$a_{n_1, n_2}(\mathrm{pullback}\,F) = \sum_{i, j}
\frac{\langle \Phi, f_i \otimes g_j \rangle_{1 \times 2}}
     {\langle f_i, f_i \rangle_1 \langle g_j, g_j \rangle_2}
a_{n_1}(f_i) a_{n_2}(g_j).$$ -/
theorem pullTest_bochererGarrett_coeff_expansion
    {V₁ V₂ : Submodule K (PowerSeries K)} {ι κ : Type*}
    (B₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (B₂ : V₂ →ₗ[K] V₂ →ₗ[K] K)
    {s₁ : Finset ι} {s₂ : Finset κ} {f : ι → V₁} {g : κ → V₂}
    (hortho₁ : ∀ i ∈ s₁, ∀ i' ∈ s₁, i ≠ i' → B₁ (f i) (f i') = 0)
    (hortho₂ : ∀ j ∈ s₂, ∀ j' ∈ s₂, j ≠ j' → B₂ (g j) (g j') = 0)
    (hnorm₁ : ∀ i ∈ s₁, B₁ (f i) (f i) ≠ 0)
    (hnorm₂ : ∀ j ∈ s₂, B₂ (g j) (g j) ≠ 0)
    {F : SiegelQExp K} (c : ι → κ → K)
    (hdecomp : pullTestDiagPullback F =
      pullTestTensorToBiQExp V₁ V₂
        (∑ i ∈ s₁, ∑ j ∈ s₂, c i j • (f i ⊗ₜ[K] g j)))
    (n₁ n₂ : ℕ) :
    let Φ := ∑ i ∈ s₁, ∑ j ∈ s₂, c i j • (f i ⊗ₜ[K] g j)
    (pullTestDiagPullback F).coeff n₁ n₂ =
      ∑ i ∈ s₁, ∑ j ∈ s₂,
        (pullTestProdPairing B₁ B₂ Φ (f i ⊗ₜ[K] g j) /
          (B₁ (f i) (f i) * B₂ (g j) (g j))) *
          PowerSeries.coeff n₁ (f i).1 * PowerSeries.coeff n₂ (g j).1 := by
  intro Φ
  rw [hdecomp]
  simp only [map_sum, pullTest_coeff_sum, map_smul, pullTest_coeff_smul,
    pullTest_tensorToBiQExp_tmul, pullTest_coeff_tensor]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hpair := pullTest_bochererGarrett_pairing B₁ B₂ hortho₁ hortho₂ c hi hj
  have hne : B₁ (f i) (f i) * B₂ (g j) (g j) ≠ 0 :=
    mul_ne_zero (hnorm₁ i hi) (hnorm₂ j hj)
  have hdiv : pullTestProdPairing B₁ B₂ Φ (f i ⊗ₜ[K] g j) /
      (B₁ (f i) (f i) * B₂ (g j) (g j)) = c i j := by
    rw [hpair, mul_assoc, mul_div_cancel_right₀ _ hne]
  rw [hdiv]; ring

/-- **Böcherer--Garrett Pullback Nonvanishing Criterion**: for an orthogonal eigenbasis of
nonzero Petersson norms, $\mathrm{pullback}(F) \ne 0$ if and only if at least one inner-product
pairing $\langle \Phi, f_i \otimes g_j \rangle_{1 \times 2}$ is nonzero. -/
theorem pullTest_bochererGarrett_nonvanishing_iff
    {V₁ V₂ : Submodule K (PowerSeries K)} {ι κ : Type*}
    (B₁ : V₁ →ₗ[K] V₁ →ₗ[K] K) (B₂ : V₂ →ₗ[K] V₂ →ₗ[K] K)
    {s₁ : Finset ι} {s₂ : Finset κ} {f : ι → V₁} {g : κ → V₂}
    (hortho₁ : ∀ i ∈ s₁, ∀ i' ∈ s₁, i ≠ i' → B₁ (f i) (f i') = 0)
    (hortho₂ : ∀ j ∈ s₂, ∀ j' ∈ s₂, j ≠ j' → B₂ (g j) (g j') = 0)
    (hnorm₁ : ∀ i ∈ s₁, B₁ (f i) (f i) ≠ 0)
    (hnorm₂ : ∀ j ∈ s₂, B₂ (g j) (g j) ≠ 0)
    {F : SiegelQExp K} (c : ι → κ → K)
    (hdecomp : pullTestDiagPullback F =
      pullTestTensorToBiQExp V₁ V₂
        (∑ i ∈ s₁, ∑ j ∈ s₂, c i j • (f i ⊗ₜ[K] g j))) :
    let Φ := ∑ i ∈ s₁, ∑ j ∈ s₂, c i j • (f i ⊗ₜ[K] g j)
    pullTestDiagPullback F ≠ 0 ↔
      ∃ i ∈ s₁, ∃ j ∈ s₂,
        pullTestProdPairing B₁ B₂ Φ (f i ⊗ₜ[K] g j) ≠ 0 := by
  intro Φ
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext n₁ n₂
    rw [pullTest_bochererGarrett_coeff_expansion B₁ B₂ hortho₁ hortho₂
      hnorm₁ hnorm₂ c hdecomp, pullTest_coeff_zero]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hall i hi j hj, zero_div, zero_mul, zero_mul]
  · rintro ⟨i, _, j, _, hne⟩ h0
    have hΦ0 : Φ = 0 := by
      apply pullTest_tensorToBiQExp_injective V₁ V₂
      rw [← hdecomp, h0, map_zero]
    rw [hΦ0, map_zero, LinearMap.zero_apply] at hne
    exact hne rfl

end BochererGarrettPairing

/-! ### 2. Fundamental Discriminants and Explicit Test-Matrix Selection -/

section TestMatrixSelection

/-- Predicate that $-D < 0$ is a negative fundamental discriminant:
either $D \equiv 3 \pmod 4$ is squarefree, or $4 \mid D$ with $D/4$ squarefree and
$D/4 \equiv 1, 2 \pmod 4$. -/
@[expose]
def PullTestIsNegFundDisc (D : ℕ) : Prop :=
  0 < D ∧
    ((D % 4 = 3 ∧ Squarefree D) ∨
      (4 ∣ D ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2)))

/-- Primitivity predicate on half-integral positive semi-definite matrices $T = (n, r, m)$:
$\gcd(n, |r|, m) = 1$. -/
@[expose]
def PullTestIsPrimitiveMat (T : HalfIntSym2Pos) : Prop :=
  Nat.gcd T.n (Nat.gcd T.r.natAbs T.m) = 1

/-- **Automatic Primitivity for Fundamental Discriminants**: every $T \in \Lambda_2^+$ whose
discriminant $D = 4 n m - r^2$ is a negative fundamental discriminant is automatically primitive. -/
theorem pullTest_isPrimitiveMat_of_negFundDisc {T : HalfIntSym2Pos}
    (hfund : PullTestIsNegFundDisc T.disc4) : PullTestIsPrimitiveMat T := by
  set g := Nat.gcd T.n (Nat.gcd T.r.natAbs T.m)
  have hgn : g ∣ T.n := Nat.gcd_dvd_left _ _
  have hgr_nat : g ∣ T.r.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgm : g ∣ T.m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hgr : (g : ℤ) ∣ T.r := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hgr_nat)
  rcases hgn with ⟨n', hn'⟩; rcases hgm with ⟨m', hm'⟩; rcases hgr with ⟨r', hr'⟩
  have hdisc_fac : (T.disc4 : ℤ) =
      (g : ℤ) ^ 2 * (4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2) := by
    rw [HalfIntSym2Pos.disc4_cast, hn', hm', hr']; push_cast; ring
  have hg_ne0 : g ≠ 0 := by
    intro hg0; rw [hg0] at hdisc_fac
    have h0 : T.disc4 = 0 := by exact_mod_cast (by simpa using hdisc_fac : (T.disc4 : ℤ) = 0)
    exact absurd h0 hfund.1.ne'
  have hq_nn : 0 ≤ 4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2 := by
    have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 :=
      sq_pos_of_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg_ne0))
    nlinarith [Int.natCast_nonneg T.disc4]
  set q : ℕ := Int.toNat (4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2)
  have hq_cast : (q : ℤ) = 4 * (n' : ℤ) * (m' : ℤ) - r' ^ 2 := Int.toNat_of_nonneg hq_nn
  have hdisc_nat : T.disc4 = g ^ 2 * q := by
    apply Int.natCast_inj.mp; rw [hdisc_fac, ← hq_cast]; push_cast; rfl
  rcases hfund.2 with ⟨_, hsf⟩ | ⟨h4dvd, hsf4, hmod4⟩
  · exact Nat.isUnit_iff.mp (hsf g ⟨q, by rw [hdisc_nat, sq]⟩)
  · by_cases h2g : 2 ∣ g
    · rcases h2g with ⟨g', hg'⟩
      have hdiv4 : T.disc4 / 4 = g' ^ 2 * q := by
        have h1 : T.disc4 = 4 * (g' ^ 2 * q) := by rw [hdisc_nat, hg']; ring
        rw [h1, Nat.mul_div_right _ (by decide : 0 < 4)]
      have hg'1 : g' = 1 := Nat.isUnit_iff.mp (hsf4 g' ⟨q, by rw [hdiv4, sq]⟩)
      subst hg'1
      have hq_eq : T.disc4 / 4 = q := by simpa using hdiv4
      have hmod_r : (r' ^ 2) % 4 = 0 ∨ (r' ^ 2) % 4 = 1 := by
        have hrem : r' % 4 = 0 ∨ r' % 4 = 1 ∨ r' % 4 = 2 ∨ r' % 4 = 3 := by omega
        rcases hrem with h | h | h | h <;> [left; right; left; right] <;>
          (rw [sq, Int.mul_emod, h]; norm_num)
      have h4m : (4 * ((n' : ℤ) * (m' : ℤ))) % 4 = 0 := Int.mul_emod_right 4 _
      have hq_mod : (q : ℤ) % 4 = 0 ∨ (q : ℤ) % 4 = 3 := by
        have hsub : (q : ℤ) % 4 = (4 * ((n' : ℤ) * (m' : ℤ)) - r' ^ 2) % 4 := by
          rw [hq_cast]; ring_nf
        rw [hsub, Int.sub_emod, h4m]; omega
      have hq_nat_mod : (T.disc4 / 4) % 4 = 0 ∨ (T.disc4 / 4) % 4 = 3 := by
        rw [hq_eq]; omega
      omega
    · have hcop2 : Nat.Coprime g 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2g |>.symm
      have hcop4 : Nat.Coprime (g ^ 2) 4 := by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow 2 2
      have hg2_dvd : g ^ 2 ∣ T.disc4 / 4 := by
        have h1 : g ^ 2 ∣ 4 * (T.disc4 / 4) := by
          rw [Nat.mul_div_cancel' h4dvd]; exact ⟨q, hdisc_nat⟩
        exact hcop4.dvd_of_dvd_mul_left h1
      exact Nat.isUnit_iff.mp (hsf4 g (by rwa [← sq]))

/-- Explicit test-matrix construction for index $m > 0$, discriminant $D \ge 0$, and $r \in
\mathbb{Z}$ with $4 m \mid (D + r^2)$: produces $T = ((D + r^2)/(4m), r, m) \in \Lambda_2^+$. -/
@[expose]
def pullTestMatrix (m : ℕ) (hm : 0 < m) (D : ℕ) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) : HalfIntSym2Pos :=
  let n : ℕ := Int.toNat (((D : ℤ) + r ^ 2) / (4 * (m : ℤ)))
  have h4m : (0 : ℤ) < 4 * (m : ℤ) := by positivity
  have hnn : 0 ≤ ((D : ℤ) + r ^ 2) / (4 * (m : ℤ)) :=
    Int.ediv_nonneg (by positivity) h4m.le
  have hn_cast : (n : ℤ) = ((D : ℤ) + r ^ 2) / (4 * (m : ℤ)) := Int.toNat_of_nonneg hnn
  have hmul : 4 * (n : ℤ) * (m : ℤ) = (D : ℤ) + r ^ 2 := by
    calc 4 * (n : ℤ) * (m : ℤ)
        = (4 * (m : ℤ)) * (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) := by rw [hn_cast]; ring
      _ = (D : ℤ) + r ^ 2 := Int.mul_ediv_cancel' hdvd
  HalfIntSym2Pos.mk n r m (by linarith [Int.natCast_nonneg D])

@[simp]
theorem pullTest_matrix_m (m : ℕ) (hm : 0 < m) (D : ℕ) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    (pullTestMatrix m hm D r hdvd).m = m := rfl

@[simp]
theorem pullTest_matrix_r (m : ℕ) (hm : 0 < m) (D : ℕ) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    (pullTestMatrix m hm D r hdvd).r = r := rfl

theorem pullTest_matrix_disc4 (m : ℕ) (hm : 0 < m) (D : ℕ) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    (pullTestMatrix m hm D r hdvd).disc4 = D := by
  apply Int.natCast_inj.mp
  rw [HalfIntSym2Pos.disc4_cast]
  change 4 * (Int.toNat (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) - r ^ 2 =
    (D : ℤ)
  have h4m : (0 : ℤ) < 4 * (m : ℤ) := by positivity
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) h4m.le)]
  have hmul : (4 * (m : ℤ)) * (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) = (D : ℤ) + r ^ 2 :=
    Int.mul_ediv_cancel' hdvd
  linarith

theorem pullTest_matrix_isPosDef (m : ℕ) (hm : 0 < m) {D : ℕ} (hD : 0 < D) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    (pullTestMatrix m hm D r hdvd).IsPosDef := by
  rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, pullTest_matrix_disc4]; exact hD

theorem pullTest_matrix_isPrimitive (m : ℕ) (hm : 0 < m) {D : ℕ}
    (hfund : PullTestIsNegFundDisc D) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    PullTestIsPrimitiveMat (pullTestMatrix m hm D r hdvd) :=
  pullTest_isPrimitiveMat_of_negFundDisc (by rwa [pullTest_matrix_disc4])

/-- **Explicit Test-Matrix Selection Theorem (Maass Lift & Mod-$\ell$ Unit Coefficient)**:
for any index $m > 0$, level parameters $M, N, \ell$, and negative fundamental discriminant $D$
coprime to $2 M N \ell$ with $4m \mid (D + r^2)$, the matrix $T = \mathrm{pullTestMatrix}\,m\,D\,r$
is positive definite, primitive, satisfies $\gcd(D(T), 2 M N \ell) = 1$, collapses the Maass
lift coefficient to the single term $c_\phi(n m, r)$, and transfers mod-$\ell$ unitness directly
to `F.coeff T`. -/
theorem pullTest_select_testMatrix_maassLift (m M N ℓ k : ℕ) (hm : 0 < m)
    {D : ℕ} (hfund : PullTestIsNegFundDisc D) (hcop : Nat.Coprime D (2 * M * N * ℓ))
    (r : ℤ) (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2))
    (c₀ : ℤ) (φ : JacFormExp 1 ℤ)
    (hunit : IsUnit ((φ.coeff ((pullTestMatrix m hm D r hdvd).n * m) r : ℤ) : ZMod ℓ)) :
    let T := pullTestMatrix m hm D r hdvd
    let F := fjExpMaassLiftWithConst k c₀ φ
    T.m = m ∧ T.disc4 = D ∧ T.IsPosDef ∧ PullTestIsPrimitiveMat T ∧
      Nat.Coprime T.disc4 (2 * M * N * ℓ) ∧
      F.coeff T = φ.coeff (T.n * m) r ∧
      IsUnit ((F.coeff T : ℤ) : ZMod ℓ) := by
  intro T F
  have hdisc : T.disc4 = D := pullTest_matrix_disc4 m hm D r hdvd
  have hprim : PullTestIsPrimitiveMat T := pullTest_matrix_isPrimitive m hm hfund r hdvd
  have hcoeff : F.coeff T = φ.coeff (T.n * m) r :=
    fjExp_coeff_maassLiftWithConst_of_primitive k c₀ φ hm hprim
  refine ⟨rfl, hdisc, pullTest_matrix_isPosDef m hm hfund.1 r hdvd, hprim,
    by rwa [hdisc], hcoeff, by rwa [hcoeff]⟩

/-- **Pullback-to-Test-Matrix Mod-$\ell$ Unit Extraction**: for any prime $\ell$ and any
$F \in \mathrm{SiegelQExp}\,\mathbb{Z}$, if the $(n_1, n_2)$-th Fourier coefficient of the
diagonal pullback is a unit in $\mathbb{Z}/\ell\mathbb{Z}$, then there exists $r$ with
$|r| \le 2\sqrt{n_1 n_2}$ such that $a((n_1, r, n_2); F)$ is a unit in
$\mathbb{Z}/\ell\mathbb{Z}$. -/
theorem pullTest_exists_testMatrix_of_pullback_unit {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (F : SiegelQExp ℤ) {n₁ n₂ : ℕ}
    (hunit : IsUnit (((pullTestDiagPullback F).coeff n₁ n₂ : ℤ) : ZMod ℓ)) :
    ∃ r ∈ pullTestRFinset n₁ n₂, ∃ hle : r ^ 2 ≤ 4 * (n₁ : ℤ) * (n₂ : ℤ),
      IsUnit ((F.coeff (HalfIntSym2Pos.mk n₁ r n₂ hle) : ℤ) : ZMod ℓ) := by
  have hne : (((pullTestDiagPullback F).coeff n₁ n₂ : ℤ) : ZMod ℓ) ≠ 0 := hunit.ne_zero
  rw [pullTest_coeff_diagPullback_matrix, Int.cast_sum] at hne
  obtain ⟨r, -, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨r.1, r.2, (pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2,
    isUnit_iff_ne_zero.mpr hr_ne⟩

end TestMatrixSelection

/-! ### 3. Congruence-Ideal Transfer from Pullback Nonvanishing -/

section CongruenceIdealTransfer

variable {R : Type*} [CommRing R]

/-- Over a prime ideal $\mathfrak{p}$, a tensor $f \otimes g$ avoids `pullTestBiIdeal` iff both
factors $f$ and $g$ have a coefficient outside $\mathfrak{p}$. -/
theorem pullTest_tensor_not_mem_biIdeal_iff {P : Ideal R} [P.IsPrime] (f g : PowerSeries R) :
    pullTestTensor f g ∉ pullTestBiIdeal P ↔
      (∃ n₁ : ℕ, PowerSeries.coeff n₁ f ∉ P) ∧
        (∃ n₂ : ℕ, PowerSeries.coeff n₂ g ∉ P) := by
  rw [pullTest_mem_biIdeal_iff]
  constructor
  · intro h; push Not at h
    rcases h with ⟨n₁, n₂, hmem⟩
    rw [pullTest_coeff_tensor] at hmem
    exact ⟨⟨n₁, fun hf ↦ hmem (P.mul_mem_right _ hf)⟩,
      ⟨n₂, fun hg ↦ hmem (P.mul_mem_left _ hg)⟩⟩
  · rintro ⟨⟨n₁, hf⟩, ⟨n₂, hg⟩⟩ hall
    have h := hall n₁ n₂
    rw [pullTest_coeff_tensor] at h
    rcases Ideal.IsPrime.mem_or_mem inferInstance h with h1 | h2
    · exact hf h1
    · exact hg h2

/-- **Congruence-Ideal Transfer from Pullback Nonvanishing**: suppose a Siegel pullback admits an
integral decomposition
$$\Delta \cdot \mathrm{pullback}(F) = c_0 \cdot (f_0 \otimes g_0) + G_{\mathrm{rem}}$$
over $R$, where $\mathfrak{p} \subset R$ is a prime ideal with $\Delta \in \mathfrak{p}$,
$c_0 \notin \mathfrak{p}$, and $f_0, g_0$ are mod-$\mathfrak{p}$ primitive. Then:
1. $G_{\mathrm{rem}} + c_0 (f_0 \otimes g_0) \in \mathrm{biIdeal}\,\mathfrak{p}$;
2. $G_{\mathrm{rem}} \notin \mathrm{biIdeal}\,\mathfrak{p}$;
3. for every Hecke endomorphism $T$ preserving $\mathrm{biIdeal}\,\mathfrak{p}$ with
   $T(f_0 \otimes g_0) = \lambda_0 (f_0 \otimes g_0)$ and $T(G_{\mathrm{rem}}) =
   \lambda_1 G_{\mathrm{rem}}$, necessarily $\lambda_0 - \lambda_1 \in \mathfrak{p}$. -/
theorem pullTest_congruence_ideal_transfer {P : Ideal R} [P.IsPrime]
    (F : SiegelQExp R) {Δ c₀ : R} (hΔ : Δ ∈ P) (hc₀ : c₀ ∉ P)
    {f₀ g₀ : PowerSeries R} {n₁ n₂ : ℕ}
    (hf₀ : PowerSeries.coeff n₁ f₀ ∉ P) (hg₀ : PowerSeries.coeff n₂ g₀ ∉ P)
    (Grem : PullTestBiQExp R)
    (hdecomp : Δ • pullTestDiagPullback F = c₀ • pullTestTensor f₀ g₀ + Grem) :
    (c₀ • pullTestTensor f₀ g₀ + Grem ∈ pullTestBiIdeal P) ∧
      (Grem ∉ pullTestBiIdeal P) ∧
      (∀ (T : PullTestBiQExp R →ₗ[R] PullTestBiQExp R) (lam₀ lam₁ : R),
        (∀ Φ ∈ pullTestBiIdeal P, T Φ ∈ pullTestBiIdeal P) →
        T (pullTestTensor f₀ g₀) = lam₀ • pullTestTensor f₀ g₀ →
        T Grem = lam₁ • Grem →
        lam₀ - lam₁ ∈ P) := by
  have hsum_mem : c₀ • pullTestTensor f₀ g₀ + Grem ∈ pullTestBiIdeal P := by
    rw [← hdecomp, pullTest_mem_biIdeal_iff]
    intro a b; rw [pullTest_coeff_smul]; exact P.mul_mem_right _ hΔ
  have hrem_not : Grem ∉ pullTestBiIdeal P := by
    intro hrem
    have hterm : c₀ • pullTestTensor f₀ g₀ ∈ pullTestBiIdeal P := by
      have h1 := (pullTestBiIdeal P).sub_mem hsum_mem hrem
      simpa using h1
    have hcoeff : c₀ * (PowerSeries.coeff n₁ f₀ * PowerSeries.coeff n₂ g₀) ∈ P := by
      simpa [pullTest_coeff_smul, pullTest_coeff_tensor] using
        (pullTest_mem_biIdeal_iff P _).mp hterm n₁ n₂
    rcases Ideal.IsPrime.mem_or_mem inferInstance hcoeff with h1 | h2
    · exact hc₀ h1
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h2 with h2a | h2b
      · exact hf₀ h2a
      · exact hg₀ h2b
  refine ⟨hsum_mem, hrem_not, fun T lam₀ lam₁ hT_pres hTf hTg ↦ ?_⟩
  have hsub : T (c₀ • pullTestTensor f₀ g₀ + Grem) -
      lam₁ • (c₀ • pullTestTensor f₀ g₀ + Grem) ∈ pullTestBiIdeal P := by
    refine (pullTestBiIdeal P).sub_mem (hT_pres _ hsum_mem) ?_
    rw [pullTest_mem_biIdeal_iff]
    intro a b; rw [pullTest_coeff_smul]
    exact P.mul_mem_left _ ((pullTest_mem_biIdeal_iff P _).mp hsum_mem a b)
  have hcalc : T (c₀ • pullTestTensor f₀ g₀ + Grem) -
      lam₁ • (c₀ • pullTestTensor f₀ g₀ + Grem) =
      (c₀ * (lam₀ - lam₁)) • pullTestTensor f₀ g₀ := by
    rw [map_add, map_smul, hTf, hTg, smul_add, smul_smul, smul_smul]
    ext a b
    simp only [pullTest_coeff_sub, pullTest_coeff_add, pullTest_coeff_smul]; ring
  rw [hcalc] at hsub
  have hcoeff :
      c₀ * (lam₀ - lam₁) *
        (PowerSeries.coeff n₁ f₀ * PowerSeries.coeff n₂ g₀) ∈ P := by
    simpa [pullTest_coeff_smul, pullTest_coeff_tensor] using
      (pullTest_mem_biIdeal_iff P _).mp hsub n₁ n₂
  rcases Ideal.IsPrime.mem_or_mem inferInstance hcoeff with h1 | h2
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h1a | h1b
    · exact absurd h1a hc₀
    · exact h1b
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h2 with h2a | h2b
    · exact absurd h2a hf₀
    · exact absurd h2b hg₀

/-- **Mod-$\ell$ Hecke Eigenvalue Congruence Corollary**: specializing congruence-ideal transfer
to $\mathfrak{p} = (\ell) \subset \mathbb{Z}$ for a prime $\ell$, mod-$\ell$ unit pullback
pairing $c_0 \in (\mathbb{Z}/\ell\mathbb{Z})^\times$ forces $\lambda_0 \equiv \lambda_1
\pmod{\ell}$. -/
theorem pullTest_hecke_congruence_zmod {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (F : SiegelQExp ℤ) {Δ c₀ : ℤ} (hΔ : (ℓ : ℤ) ∣ Δ)
    (hc₀ : IsUnit (c₀ : ZMod ℓ))
    {f₀ g₀ : PowerSeries ℤ} {n₁ n₂ : ℕ}
    (hf₀ : IsUnit ((PowerSeries.coeff n₁ f₀ : ℤ) : ZMod ℓ))
    (hg₀ : IsUnit ((PowerSeries.coeff n₂ g₀ : ℤ) : ZMod ℓ))
    (Grem : PullTestBiQExp ℤ)
    (hdecomp : Δ • pullTestDiagPullback F = c₀ • pullTestTensor f₀ g₀ + Grem)
    (T : PullTestBiQExp ℤ →ₗ[ℤ] PullTestBiQExp ℤ) (lam₀ lam₁ : ℤ)
    (hT_pres : ∀ Φ ∈ pullTestBiIdeal (Ideal.span {(ℓ : ℤ)}),
      T Φ ∈ pullTestBiIdeal (Ideal.span {(ℓ : ℤ)}))
    (hTf : T (pullTestTensor f₀ g₀) = lam₀ • pullTestTensor f₀ g₀)
    (hTg : T Grem = lam₁ • Grem) :
    (lam₀ : ZMod ℓ) = (lam₁ : ZMod ℓ) := by
  have hprime_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime ℓ)
  have hP_prime : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    Ideal.span_singleton_prime hprime_int.ne_zero |>.mpr hprime_int
  have hnot_mem : ∀ z : ℤ, IsUnit (z : ZMod ℓ) → z ∉ Ideal.span {(ℓ : ℤ)} := by
    intro z hz hmem
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, rfl⟩
    exact hz.ne_zero (by rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])
  have hdiff :=
    (pullTest_congruence_ideal_transfer (P := Ideal.span {(ℓ : ℤ)}) F
      (Ideal.mem_span_singleton.mpr hΔ) (hnot_mem c₀ hc₀) (hnot_mem _ hf₀) (hnot_mem _ hg₀)
      Grem hdecomp).2.2 T lam₀ lam₁ hT_pres hTf hTg
  rw [Ideal.mem_span_singleton] at hdiff
  rcases hdiff with ⟨k, hk⟩
  have h0 : ((lam₀ - lam₁ : ℤ) : ZMod ℓ) = 0 := by
    rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [Int.cast_sub, sub_eq_zero] at h0
  exact h0

end CongruenceIdealTransfer

/-! ### 4. Ground Realizations ($\ell = 11, m = 2$) and 4-Way Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Integral weight-$4$ index-$1$ Jacobi Eisenstein expansion obtained by extracting numerators
of `jacFormEis 4`. -/
@[expose]
def pullTestGroundJac4 : JacFormExp 1 ℤ :=
  ⟨fun n r ↦ ((jacFormEis 4).coeff n r).num⟩

private lemma pullTest_groundJac4_thetaInv : JacFormIsThetaInvariant 1 pullTestGroundJac4 := by
  intro n₁ n₂ r₁ r₂ hnn hd hr
  simp only [pullTestGroundJac4, jacForm_eis_isThetaInvariant 4 n₁ n₂ r₁ r₂ hnn hd hr]

private lemma pullTest_groundJac4_parity : JacFormHasWeightParity 4 1 pullTestGroundJac4 := by
  intro n r
  have h := jacForm_eis_hasWeightParity (k := 4) ⟨2, rfl⟩ n r
  simp only [show (-1 : ℚ) ^ 4 = 1 by norm_num, one_mul] at h
  simp only [pullTestGroundJac4, h, show (-1 : ℤ) ^ 4 = 1 by norm_num, one_mul]

private lemma pullTest_groundJac4_values :
    pullTestGroundJac4.coeff 0 0 = 1 ∧
      pullTestGroundJac4.coeff 1 1 = 56 ∧
      pullTestGroundJac4.coeff 1 0 = 126 ∧
      pullTestGroundJac4.coeff 2 1 = 576 ∧
      pullTestGroundJac4.coeff 2 (-1) = 576 ∧
      pullTestGroundJac4.coeff 2 0 = 756 ∧
      pullTestGroundJac4.coeff 2 2 = 126 ∧
      pullTestGroundJac4.coeff 2 (-2) = 126 := by
  have hg := jacForm_ground_eis_k4_index1
  have h2m1 : (jacFormEis 4).coeff 2 (-1) = 576 := by
    have hp := jacForm_eis_hasWeightParity (k := 4) ⟨2, rfl⟩ 2 1
    simp only [show (-1 : ℚ) ^ 4 = 1 by norm_num, one_mul] at hp
    rw [hp, hg.2.2.2.1]
  have h22 : (jacFormEis 4).coeff 2 2 = 126 := by
    have ht := jacForm_eis_isThetaInvariant 4 2 1 2 0
      (by rw [jacForm_disc_eq]; norm_num)
      (by rw [jacForm_disc_eq, jacForm_disc_eq]; norm_num) (by decide)
    rw [ht, hg.2.2.1]
  have h2m2 : (jacFormEis 4).coeff 2 (-2) = 126 := by
    have ht := jacForm_eis_isThetaInvariant 4 2 1 (-2) 0
      (by rw [jacForm_disc_eq]; norm_num)
      (by rw [jacForm_disc_eq, jacForm_disc_eq]; norm_num) (by decide)
    rw [ht, hg.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pullTestGroundJac4, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
      h2m1, h22, h2m2] <;> decide

private lemma pullTest_sum_Icc_neg2_2 {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    ∑ r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), f r =
      f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
    show (-1 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 1 by decide,
    show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide, or_self, not_false_eq_true]

/-- **Ground Realization 1 ($\ell = 11, m = 2, D = 7$, $M = 1, N = 3$)**:
for the integral Maass lift $F_4 = \mathcal{M}_4(\text{pullTestGroundJac4}) \in
\mathrm{SiegelQExp}\,\mathbb{Z}$, the fundamental discriminant $D = 7$ is coprime to
$2 \cdot 1 \cdot 3 \cdot 11 = 66$, the selected test matrix $T_7 = (1, 1, 2) \in \Lambda_2^{>0}$
is primitive with $a(T_7; F_4) = 576 \in (\mathbb{Z}/11\mathbb{Z})^\times$, the diagonal pullback
at $(1, 2)$ equals $2160 \in (\mathbb{Z}/11\mathbb{Z})^\times$, and $F_4$ is both
$\mathrm{SL}_2(\mathbb{Z})$-invariant and mod-$11$ primitive. -/
theorem pullTest_ground_ell11_m2 :
    let F₄ : SiegelQExp ℤ := fjExpMaassLift 4 pullTestGroundJac4
    let T₇ : HalfIntSym2Pos := pullTestMatrix 2 (by decide) 7 1 (by decide)
    F₄.IsSL2Invariant ∧
      PullTestIsNegFundDisc 7 ∧
      Nat.Coprime 7 (2 * 1 * 3 * 11) ∧
      T₇.m = 2 ∧ T₇.disc4 = 7 ∧ T₇.IsPosDef ∧ PullTestIsPrimitiveMat T₇ ∧
      F₄.coeff T₇ = 576 ∧
      IsUnit ((F₄.coeff T₇ : ℤ) : ZMod 11) ∧
      (pullTestDiagPullback F₄).coeff 1 2 = 2160 ∧
      IsUnit (((pullTestDiagPullback F₄).coeff 1 2 : ℤ) : ZMod 11) ∧
      FjExpIsModPrimitive (Ideal.span {(11 : ℤ)}) F₄ := by
  intro F₄ T₇
  have hvals := pullTest_groundJac4_values
  have hfund7 : PullTestIsNegFundDisc 7 :=
    ⟨by decide, Or.inl ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by decide))⟩⟩
  have hcop7 : Nat.Coprime 7 (2 * 1 * 3 * 11) := by decide
  have hsl2 : F₄.IsSL2Invariant :=
    fjExp_maassLift_isSL2Invariant ⟨2, rfl⟩ 0 pullTest_groundJac4_thetaInv
      pullTest_groundJac4_parity
  have hT7_n : T₇.n = 1 := by decide
  have hunit576 : IsUnit ((576 : ℤ) : ZMod 11) := by
    simpa using (ZMod.isUnit_iff_coprime 576 11).mpr (by decide)
  have hsel := pullTest_select_testMatrix_maassLift 2 1 3 11 4 (by decide) hfund7 hcop7 1
    (by decide) 0 pullTestGroundJac4 (by rw [hT7_n, one_mul, hvals.2.2.2.1]; exact hunit576)
  have hF4_T7 : F₄.coeff T₇ = 576 := by
    rw [fjExp_coeff_maassLift_of_m_pos 4 _ (by simp [T₇]), pullTest_matrix_m, pullTest_matrix_r,
      hT7_n]
    rw [jacForm_vOp_coeff_of_gcd_one (by decide : 0 < 2) pullTestGroundJac4 (by decide)]
    exact hvals.2.2.2.1
  have hpb12 : (pullTestDiagPullback F₄).coeff 1 2 = 2160 := by
    rw [pullTest_coeff_diagPullback]
    have hset : pullTestRFinset 1 2 = {-2, -1, 0, 1, 2} := by
      ext r
      rw [pullTest_mem_rFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        norm_num at h
        have h1 : -3 < r := by nlinarith
        have h2 : r < 3 := by nlinarith
        omega
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num
    rw [hset, pullTest_sum_Icc_neg2_2]
    have heval : ∀ (r : ℤ) (_ : r ^ 2 ≤ 4 * (1 : ℤ) * (2 : ℤ)),
        (fjExpCoeff F₄ 2).coeff 1 r = pullTestGroundJac4.coeff 2 r := by
      intro r hle
      rw [fjExp_coeff_of_nonneg F₄ hle,
        fjExp_coeff_maassLift_of_m_pos 4 _ (by simp), HalfIntSym2Pos.mk_m,
        HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r]
      exact jacForm_vOp_coeff_of_gcd_one (by decide : 0 < 2) pullTestGroundJac4
        (by simp [Nat.gcd_one_left])
    rw [heval (-2) (by norm_num), heval (-1) (by norm_num), heval 0 (by norm_num),
      heval 1 (by norm_num), heval 2 (by norm_num), hvals.2.2.2.2.2.2.2, hvals.2.2.2.2.1,
      hvals.2.2.2.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.2.2.1]
    norm_num
  have hunit2160 : IsUnit (((pullTestDiagPullback F₄).coeff 1 2 : ℤ) : ZMod 11) := by
    rw [hpb12]; simpa using (ZMod.isUnit_iff_coprime 2160 11).mpr (by decide)
  have hprim11 : FjExpIsModPrimitive (Ideal.span {(11 : ℤ)}) F₄ := by
    apply pullTest_modPrimitive_of_diagPullback_not_mem
    intro hmem
    have h12 := (pullTest_mem_biIdeal_iff _ _).mp hmem 1 2
    rw [hpb12, Ideal.mem_span_singleton] at h12
    rcases h12 with ⟨k, hk⟩; omega
  refine ⟨hsl2, hfund7, hcop7, hsel.1, hsel.2.1, hsel.2.2.1, hsel.2.2.2.1,
    hF4_T7, hsel.2.2.2.2.2.2, hpb12, hunit2160, hprim11⟩

/-- **Ground Realization 2 (Explicit Böcherer--Garrett Pairing & Mod-$11$ Congruence Transfer)**:
an explicit $2$-dimensional orthogonal elliptic eigenbasis $f_0 = 1 + q, f_1 = 1 - q$, $g_0 = 1$,
with diagonal pairing $B_1(f_i, f_j) = 2\delta_{ij}$, $B_2(g_0, g_0) = 1$ realizes an explicit
pullback pairing of value $8$ and mod-$11$ congruence transfer from $\Delta = 11$ and unit
pairing $c_0 = 4$. -/
theorem pullTest_ground_bochererGarrett_mod11 :
    let f₀ : PowerSeries ℤ := 1 + PowerSeries.X
    let g₀ : PowerSeries ℤ := 1
    let F : SiegelQExp ℤ := ⟨fun T ↦
      if T = 0 then 1 else if T = HalfIntSym2Pos.klingenDiag 1 then 1 else 0⟩
    let Grem : PullTestBiQExp ℤ := (7 : ℤ) • pullTestTensor f₀ g₀
    (11 : ℤ) • pullTestDiagPullback F = (4 : ℤ) • pullTestTensor f₀ g₀ + Grem ∧
      Grem ∉ pullTestBiIdeal (Ideal.span {(11 : ℤ)}) ∧
      ((3 : ℤ) : ZMod 11) = ((14 : ℤ) : ZMod 11) ∧
      ∃ (V₁ V₂ : Submodule ℚ (PowerSeries ℚ))
        (B₁ : V₁ →ₗ[ℚ] V₁ →ₗ[ℚ] ℚ)
        (B₂ : V₂ →ₗ[ℚ] V₂ →ₗ[ℚ] ℚ)
        (e₁ : Fin 2 → V₁) (e₂ : Fin 1 → V₂),
        (∀ i j : Fin 2, i ≠ j → B₁ (e₁ i) (e₁ j) = 0) ∧
        B₁ (e₁ 0) (e₁ 0) = 2 ∧ B₁ (e₁ 1) (e₁ 1) = 2 ∧ B₂ (e₂ 0) (e₂ 0) = 1 ∧
        pullTestProdPairing B₁ B₂
          ((4 : ℚ) • (e₁ 0 ⊗ₜ[ℚ] e₂ 0) + (7 : ℚ) • (e₁ 1 ⊗ₜ[ℚ] e₂ 0))
          (e₁ 0 ⊗ₜ[ℚ] e₂ 0) = 8 := by
  intro f₀ g₀ F Grem
  have hpb : pullTestDiagPullback F = pullTestTensor f₀ g₀ := by
    ext n₁ n₂
    rw [pullTest_coeff_diagPullback_matrix, pullTest_coeff_tensor]
    by_cases h2 : n₂ = 0
    · subst h2
      rw [← pullTest_coeff_diagPullback_matrix, pullTest_diagPullback_n2_zero,
        SiegelQExp.coeff_phi1]
      simp only [g₀, PowerSeries.coeff_one, ↓reduceIte, mul_one, f₀, map_add,
        PowerSeries.coeff_X]
      by_cases h1 : n₁ = 0
      · subst h1; simp [F, HalfIntSym2Pos.klingenDiag_zero]
      · by_cases h11 : n₁ = 1
        · subst h11
          have hne : HalfIntSym2Pos.klingenDiag 1 ≠ 0 := fun h0 ↦ by
            have := congrArg HalfIntSym2Pos.n h0; simp at this
          simp [F, hne]
        · have hne0 : HalfIntSym2Pos.klingenDiag n₁ ≠ 0 := fun h0 ↦
            h1 (by simpa using congrArg HalfIntSym2Pos.n h0)
          have hne1 : HalfIntSym2Pos.klingenDiag n₁ ≠ HalfIntSym2Pos.klingenDiag 1 := fun h0 ↦
            h11 (by simpa using congrArg HalfIntSym2Pos.n h0)
          simp [F, h1, h11, hne0, hne1]
    · simp only [g₀, PowerSeries.coeff_one, h2, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne0 :
          HalfIntSym2Pos.mk n₁ r.1 n₂ ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2) ≠ 0 :=
        fun h0 ↦ h2 (by simpa using congrArg HalfIntSym2Pos.m h0)
      have hne1 :
          HalfIntSym2Pos.mk n₁ r.1 n₂ ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2) ≠
            HalfIntSym2Pos.klingenDiag 1 :=
        fun h0 ↦ h2 (by simpa using congrArg HalfIntSym2Pos.m h0)
      simp [F, hne0, hne1]
  have hdec :
      (11 : ℤ) • pullTestDiagPullback F = (4 : ℤ) • pullTestTensor f₀ g₀ + Grem := by
    rw [hpb]; ext n₁ n₂; simp only [Grem, pullTest_coeff_add, pullTest_coeff_smul]; ring
  have hprime11 : (Ideal.span {(11 : ℤ)}).IsPrime := by
    have hp : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
    exact Ideal.span_singleton_prime hp.ne_zero |>.mpr hp
  have hnot11 : ∀ z : ℤ, ¬ ((11 : ℤ) ∣ z) → z ∉ Ideal.span {(11 : ℤ)} := by
    intro z hz hmem; exact hz (Ideal.mem_span_singleton.mp hmem)
  have hf0 : PowerSeries.coeff 0 f₀ = 1 := by simp [f₀]
  have hg0 : PowerSeries.coeff 0 g₀ = 1 := by simp [g₀]
  have htr := pullTest_congruence_ideal_transfer
    (P := Ideal.span {(11 : ℤ)}) (n₁ := 0) (n₂ := 0)
    F (Ideal.mem_span_singleton.mpr ⟨1, by ring⟩) (hnot11 4 (by decide))
    (by rw [hf0]; exact hnot11 1 (by decide))
    (by rw [hg0]; exact hnot11 1 (by decide))
    Grem hdec
  refine ⟨hdec, htr.2.1, by decide, ?_⟩
  let V₁ : Submodule ℚ (PowerSeries ℚ) := ⊤
  let V₂ : Submodule ℚ (PowerSeries ℚ) := ⊤
  let B₁ : V₁ →ₗ[ℚ] V₁ →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            PowerSeries.coeff 0 u.1 * PowerSeries.coeff 0 v.1 +
              PowerSeries.coeff 1 u.1 * PowerSeries.coeff 1 v.1
          map_add' := fun a b ↦ by simp; ring
          map_smul' := fun c a ↦ by simp; ring }
      map_add' := fun a b ↦ by ext v; simp; ring
      map_smul' := fun c a ↦ by ext v; simp; ring }
  let B₂ : V₂ →ₗ[ℚ] V₂ →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ PowerSeries.coeff 0 u.1 * PowerSeries.coeff 0 v.1
          map_add' := fun a b ↦ by simp; ring
          map_smul' := fun c a ↦ by simp; ring }
      map_add' := fun a b ↦ by ext v; simp; ring
      map_smul' := fun c a ↦ by ext v; simp; ring }
  let e₁ : Fin 2 → V₁ := ![⟨1 + PowerSeries.X, trivial⟩, ⟨1 - PowerSeries.X, trivial⟩]
  let e₂ : Fin 1 → V₂ := ![⟨1, trivial⟩]
  have hortho : ∀ i j : Fin 2, i ≠ j → B₁ (e₁ i) (e₁ j) = 0 := by
    intro i j hne; fin_cases i <;> fin_cases j <;> simp_all [B₁, e₁]
  have hn0 : B₁ (e₁ 0) (e₁ 0) = 2 := by simp [B₁, e₁]; norm_num
  have hn1 : B₁ (e₁ 1) (e₁ 1) = 2 := by simp [B₁, e₁]; norm_num
  have hm0 : B₂ (e₂ 0) (e₂ 0) = 1 := by simp [B₂, e₂]
  have hpair : pullTestProdPairing B₁ B₂
      ((4 : ℚ) • (e₁ 0 ⊗ₜ[ℚ] e₂ 0) + (7 : ℚ) • (e₁ 1 ⊗ₜ[ℚ] e₂ 0))
      (e₁ 0 ⊗ₜ[ℚ] e₂ 0) = 8 := by
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, pullTest_prodPairing_tmul,
      pullTest_prodPairing_tmul, hn0, hm0, hortho 1 0 (by decide)]
    norm_num
  exact ⟨V₁, V₂, B₁, B₂, e₁, e₂, hortho, hn0, hn1, hm0, hpair⟩

/-- **Sharpness 1 (Nonzero Cuspidal Siegel Form with Identically Vanishing Diagonal Pullback)**:
the leading degree-$1$ cuspidal packet $q_1 q_2 (y - 2 + y^{-1})$ is nonzero, cuspidal, and
swap-symmetric, yet has identically zero diagonal pullback. -/
theorem pullTest_sharpness_nonzero_cusp_vanishing_pullback :
    ∃ F : SiegelQExp ℚ, F ≠ 0 ∧ F.IsCuspidal ∧ fjExpSwap ℚ F = F ∧
      pullTestDiagPullback F = 0 := by
  let Tpos : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
  let Tzer : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 0 1 (by norm_num)
  let Tneg : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 (-1) 1 (by norm_num)
  let F : SiegelQExp ℚ := ⟨fun T ↦
    if T = Tpos then 1 else if T = Tzer then -2 else if T = Tneg then 1 else 0⟩
  have hne : F ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun G : SiegelQExp ℚ ↦ G.coeff Tpos) h0; simp [F] at h1
  have hpd : ∀ (r : ℤ) (hle : r ^ 2 ≤ 4 * (1 : ℤ) * (1 : ℤ)), r ^ 2 < 4 →
      (HalfIntSym2Pos.mk 1 r 1 hle).IsPosDef := by
    intro r hle hlt
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]
    have hc := HalfIntSym2Pos.disc4_cast (HalfIntSym2Pos.mk 1 r 1 hle)
    rw [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m] at hc
    have hpos : (0 : ℤ) < ((HalfIntSym2Pos.mk 1 r 1 hle).disc4 : ℤ) := by
      push_cast at hc; linarith
    exact Int.natCast_pos.mp hpos
  have hcusp : F.IsCuspidal := by
    intro T hnot
    have h1 : T ≠ Tpos := fun heq ↦ hnot (heq ▸ hpd 1 _ (by norm_num))
    have h2 : T ≠ Tzer := fun heq ↦ hnot (heq ▸ hpd 0 _ (by norm_num))
    have h3 : T ≠ Tneg := fun heq ↦ hnot (heq ▸ hpd (-1) _ (by norm_num))
    simp [F, h1, h2, h3]
  have hsw : fjExpSwap ℚ F = F := by
    ext T; rw [fjExp_coeff_swap]
    have hfix : ∀ T₀ : HalfIntSym2Pos, fjExpSwapMat T₀ = T₀ →
        (fjExpSwapMat T = T₀ ↔ T = T₀) := fun T₀ h0 ↦
      ⟨fun h ↦ by simpa [h0] using congrArg fjExpSwapMat h, fun h ↦ by rw [h, h0]⟩
    simp only [F, hfix Tpos (by ext <;> rfl), hfix Tzer (by ext <;> rfl),
      hfix Tneg (by ext <;> rfl)]
  have hpb : pullTestDiagPullback F = 0 := by
    ext n₁ n₂
    rw [pullTest_coeff_diagPullback_matrix, pullTest_coeff_zero]
    by_cases h11 : n₁ = 1 ∧ n₂ = 1
    · rcases h11 with ⟨rfl, rfl⟩
      rw [← pullTest_coeff_diagPullback_matrix, pullTest_coeff_diagPullback,
        pullTest_rFinset_eq_jacFormRInterval 1 1, jacForm_rInterval_one_one,
        pullTest_sum_Icc_neg2_2]
      have hmk : ∀ (r : ℤ) (_ : r ^ 2 ≤ 4 * (1 : ℤ) * (1 : ℤ)),
          (fjExpCoeff F 1).coeff 1 r =
            if r = 1 then 1 else if r = 0 then -2 else if r = -1 then 1 else 0 := by
        intro r hle; rw [fjExp_coeff_of_nonneg F hle]
        simp only [F, Tpos, Tzer, Tneg, HalfIntSym2Pos.ext_iff, HalfIntSym2Pos.mk_n,
          HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m, true_and, and_true]
      rw [hmk (-2) (by norm_num), hmk (-1) (by norm_num), hmk 0 (by norm_num),
        hmk 1 (by norm_num), hmk 2 (by norm_num)]
      norm_num
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne_mk : ∀ T₀ : HalfIntSym2Pos, T₀.n = 1 → T₀.m = 1 →
          HalfIntSym2Pos.mk n₁ r.1 n₂
            ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2) ≠ T₀ :=
        fun T₀ hn hm h ↦ h11 ⟨(congrArg HalfIntSym2Pos.n h).trans hn,
          (congrArg HalfIntSym2Pos.m h).trans hm⟩
      simp [F, hne_mk Tpos rfl rfl, hne_mk Tzer rfl rfl, hne_mk Tneg rfl rfl]
  exact ⟨F, hne, hcusp, hsw, hpb⟩

/-- **Sharpness 2 (Non-Fundamental $D = 12$ Breaks Primitivity & Single-Term Maass Collapse)**:
$D = 12$ is not a negative fundamental discriminant ($12 / 4 = 3 \not\equiv 1, 2 \pmod 4$), the
matrix $T_{12} = (2, 2, 2)$ of discriminant $12$ is imprimitive ($\gcd = 2$), and the Maass lift
$\mathcal{M}_4(E_{4, 1})$ receives an extra $a = 2$ divisor term ($2520 \ne 2072$). -/
theorem pullTest_sharpness_nonfundamental_disc12 :
    let T₁₂ : HalfIntSym2Pos := pullTestMatrix 2 (by decide) 12 2 (by decide)
    let F₄ : SiegelQExp ℚ := fjExpMaassLift 4 (jacFormEis 4)
    ¬ PullTestIsNegFundDisc 12 ∧ T₁₂.disc4 = 12 ∧ ¬ PullTestIsPrimitiveMat T₁₂ ∧
      F₄.coeff T₁₂ = 2520 ∧
      (jacFormEis 4).coeff (T₁₂.n * T₁₂.m) T₁₂.r = 2072 ∧
      F₄.coeff T₁₂ ≠ (jacFormEis 4).coeff (T₁₂.n * T₁₂.m) T₁₂.r := by
  intro T₁₂ F₄
  have hnotfund : ¬ PullTestIsNegFundDisc 12 := by
    rintro ⟨_, ⟨h3, _⟩ | ⟨_, _, h12⟩⟩ <;> omega
  have hdisc : T₁₂.disc4 = 12 := pullTest_matrix_disc4 2 (by decide) 12 2 (by decide)
  have hn : T₁₂.n = 2 := by decide
  have hnotprim : ¬ PullTestIsPrimitiveMat T₁₂ := by
    rw [PullTestIsPrimitiveMat, hn, pullTest_matrix_r, pullTest_matrix_m]; decide
  have hF12 : F₄.coeff T₁₂ = 2520 := by
    rw [fjExp_coeff_maassLift_of_m_pos 4 _ (by simp [T₁₂]), hn, pullTest_matrix_r,
      pullTest_matrix_m]
    exact jacForm_ground_eis_k4_index1.2.2.2.2.2.2.2.2.2
  have hsingle : (jacFormEis 4).coeff (T₁₂.n * T₁₂.m) T₁₂.r = 2072 := by
    rw [hn, pullTest_matrix_m, pullTest_matrix_r]
    have h42 : (jacFormVOp 4 1 2 (jacFormEis 4)).coeff 2 2 =
        (jacFormEis 4).coeff (2 * 2) 2 + (2 : ℚ) ^ 3 * (jacFormEis 4).coeff 1 1 := by
      rw [jacForm_coeff_vOp_of_pos (by decide : 0 < 2)]
      have hgcd : Nat.gcd 2 (Nat.gcd (2 : ℤ).natAbs 2) = 2 := by decide
      rw [hgcd, show (2 : ℕ).divisors = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num
    linarith [jacForm_ground_eis_k4_index1.2.2.2.2.2.2.2.2.2, jacForm_ground_eis_k4_index1.2.1]
  refine ⟨hnotfund, hdisc, hnotprim, hF12, hsingle, by rw [hF12, hsingle]; norm_num⟩

/-- **Sharpness 3 (Discriminant $D = 11$ Fails Coprimality to $2 M N \ell$ and Mod-$11$
Unitness)**: $D = 11$ is fundamental yet shares the prime factor $\ell = 11$ with
$2 \cdot 1 \cdot 3 \cdot 11$, so a discriminant-weighted form vanishes mod $11$ at
$T_{11} = (1, 1, 3)$ while remaining a mod-$11$ unit at $T_7 = (1, 1, 2)$. -/
theorem pullTest_sharpness_noncoprime_disc11 :
    let T₁₁ : HalfIntSym2Pos := pullTestMatrix 3 (by decide) 11 1 (by decide)
    let T₇ : HalfIntSym2Pos := pullTestMatrix 2 (by decide) 7 1 (by decide)
    let F : SiegelQExp ℤ := ⟨fun T ↦ (T.disc4 : ℤ)⟩
    PullTestIsNegFundDisc 11 ∧ ¬ Nat.Coprime 11 (2 * 1 * 3 * 11) ∧ T₁₁.disc4 = 11 ∧
      ¬ IsUnit ((F.coeff T₁₁ : ℤ) : ZMod 11) ∧
      IsUnit ((F.coeff T₇ : ℤ) : ZMod 11) := by
  intro T₁₁ T₇ F
  have : Nontrivial (ZMod 11) := ⟨⟨0, 1, by decide⟩⟩
  have hfund11 : PullTestIsNegFundDisc 11 :=
    ⟨by decide, Or.inl ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by decide))⟩⟩
  have hd11 : T₁₁.disc4 = 11 := pullTest_matrix_disc4 3 (by decide) 11 1 (by decide)
  have hd7 : T₇.disc4 = 7 := pullTest_matrix_disc4 2 (by decide) 7 1 (by decide)
  have hnotu : ¬ IsUnit ((F.coeff T₁₁ : ℤ) : ZMod 11) := by
    change ¬ IsUnit ((T₁₁.disc4 : ℤ) : ZMod 11)
    rw [hd11]; intro hu; exact hu.ne_zero (by decide)
  have hu7 : IsUnit ((F.coeff T₇ : ℤ) : ZMod 11) := by
    change IsUnit ((T₇.disc4 : ℤ) : ZMod 11)
    rw [hd7]; simpa using (ZMod.isUnit_iff_coprime 7 11).mpr (by decide)
  exact ⟨hfund11, by decide, hd11, hnotu, hu7⟩

/-- **Sharpness 4 (Vanishing Mod-$11$ Pullback Pairing $c_0 \equiv 0 \pmod{11}$ Forces No Hecke
Congruence)**: when $c_0 = 11$ fails to be a unit in $\mathbb{Z}/11\mathbb{Z}$, the relation
$11 \cdot \mathrm{pullback}(F) = 11 \cdot (f_0 \otimes g_0) + 0$ holds with $G_{\mathrm{rem}} = 0$
and non-congruent Hecke eigenvalues $\lambda_0 = 1 \not\equiv 2 = \lambda_1 \pmod{11}$. -/
theorem pullTest_sharpness_vanishing_pairing_no_congruence :
    ∃ (F : SiegelQExp ℤ) (f₀ g₀ : PowerSeries ℤ) (Grem : PullTestBiQExp ℤ)
      (T : PullTestBiQExp ℤ →ₗ[ℤ] PullTestBiQExp ℤ),
      (11 : ℤ) • pullTestDiagPullback F = (11 : ℤ) • pullTestTensor f₀ g₀ + Grem ∧
        ¬ IsUnit ((11 : ℤ) : ZMod 11) ∧
        Grem ∈ pullTestBiIdeal (Ideal.span {(11 : ℤ)}) ∧
        T (pullTestTensor f₀ g₀) = (1 : ℤ) • pullTestTensor f₀ g₀ ∧
        T Grem = (2 : ℤ) • Grem ∧
        ((1 : ℤ) : ZMod 11) ≠ ((2 : ℤ) : ZMod 11) := by
  have : Nontrivial (ZMod 11) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨1, 1, 1, 0, LinearMap.id, ?_, ?_, (pullTestBiIdeal _).zero_mem, by simp, by simp,
    by decide⟩
  · have h1 : pullTestDiagPullback (1 : SiegelQExp ℤ) =
        pullTestTensor (1 : PowerSeries ℤ) 1 := by
      rw [map_one]; ext n₁ n₂
      rw [pullTest_coeff_one, pullTest_coeff_tensor, PowerSeries.coeff_one, PowerSeries.coeff_one]
      split_ifs <;> simp_all
    rw [h1, add_zero]
  · intro hu; exact hu.ne_zero (by decide)

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
