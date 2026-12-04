module

public import PaperLib.NumberTheory.PadicHodge.BPair
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bloch–Kato Subspaces and Fontaine's Dual Exponential Homomorphism

Under standard Lean axioms, this module develops filtered Dieudonné modules, Fontaine's connecting
exact sequence, the Bloch–Kato subspaces $H^1_e(V) \le H^1_f(V) \le H^1_g(V) \le H^1(V)$ and
singular quotient $H^1_s(V) = H^1(V) / H^1_f(V)$, local Tate and de Rham duality pairings, and
Fontaine's dual exponential homomorphism $\exp^* : H^1_s(V) \to \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$
following Bloch and Kato (1990) and Kato (2004, Section 6).

## Main declarations

* **Decreasing Hodge filtrations and tangent quotients**: `DecreasingFiltration`,
  `DecreasingFiltration.cotangentSubspace`, `DecreasingFiltration.tangentProj`,
  `DecreasingFiltration.finrank_cotangent_add_tangent`, `DecreasingFiltration.hodgeWeightMult`,
  `DecreasingFiltration.sum_hodgeWeightMult_range`, `DecreasingFiltration.stepAt`,
  `DecreasingFiltration.IsExhaustive`, `DecreasingFiltration.IsSeparated`.
* **Crystalline Frobenius operator $1 - \varphi$**: `oneMinusPhi`, `phiFixedSubspace`,
  `finrank_range_oneMinusPhi_add_phiFixedSubspace`,
  `surjective_oneMinusPhi_iff_phiFixedSubspace_eq_bot`,
  `bijective_oneMinusPhi_iff_phiFixedSubspace_eq_bot`, `oneMinusPhiEquiv`.
* **Fontaine's connecting sequence and Bloch–Kato subspaces**: `BlochKatoComplex`,
  `BlochKatoComplex.fontaineMap`, `BlochKatoComplex.invariantSubspace`,
  `BlochKatoComplex.blochKatoExp`, `BlochKatoComplex.blochKatoE`, `BlochKatoComplex.blochKatoF`,
  `BlochKatoComplex.blochKatoG`, `BlochKatoComplex.finrank_blochKatoF_eq_tangent_add_invariant`,
  `BlochKatoComplex.finrank_blochKatoF_eq_e_add_phiFixed`,
  `BlochKatoComplex.blochKatoE_eq_blochKatoF_iff`, `BlochKatoComplex.singularProj`.
* **Local Tate/de Rham duality and Fontaine's dual exponential $\exp^*$**: `BlochKatoDuality`,
  `BlochKatoDuality.cotangentTangentPairing`, `BlochKatoDuality.isPerfPair_cotangentTangentPairing`,
  `BlochKatoDuality.singularCrystallinePairing`, `BlochKatoDuality.dualExp`,
  `BlochKatoDuality.dualExpTotal`, `BlochKatoDuality.deRhamPairing_dualExp_singularProj`,
  `BlochKatoDuality.eq_dualExp_of_adjoint`, `BlochKatoDuality.ker_dualExpTotal_eq_blochKatoG`,
  `BlochKatoDuality.ker_dualExp_eq_map_blochKatoG`,
  `BlochKatoDuality.injective_dualExp_iff_dual_phiFixed_eq_bot`,
  `BlochKatoDuality.orth_range_dualExp_eq_ker_dual_exp`,
  `BlochKatoDuality.surjective_dualExp_iff_injective_dual_exp`,
  `BlochKatoDuality.bijective_dualExp_iff`, `BlochKatoDuality.dualExpEquiv`.
* **Classical rational realizations and exceptional-zero sharpness**: `tateKummerDuality`,
  `modularSelfDuality`, `splitMultiplicativeDuality`, `bijective_dualExp_modularSelfDuality`,
  `splitMultiplicative_singular_ne_zero_and_dualExp_eq_zero`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, Progr. Math. 86, 1990.
* J.-M. Fontaine and B. Perrin-Riou, *Autour des conjectures de Bloch et Kato*, PSPM 55, 1994.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295,
  2004.
-/

@[expose] public section

namespace PadicHodge.FontaineDualExponential

/-! ### 1. Decreasing Hodge Filtrations, Cotangent Subspace, and Tangent Quotient -/
/-- A decreasing $\mathbb{Z}$-indexed Hodge filtration $\mathrm{Fil}^\bullet D_{\mathrm{dR}}$ on a
$K$-vector space $D_{\mathrm{dR}}$, satisfying $\mathrm{Fil}^j \le \mathrm{Fil}^i$ for $i \le j$. -/
structure DecreasingFiltration (K DdR : Type*) [Field K] [AddCommGroup DdR] [Module K DdR] where
  /-- The $i$-th filtration step $\mathrm{Fil}^i D_{\mathrm{dR}}$. -/
  fil : ℤ → Submodule K DdR
  /-- Decreasing monotonicity: $i \le j \implies \mathrm{Fil}^j \le \mathrm{Fil}^i$. -/
  antitone_fil : Antitone fil
section FiltrationBasic

variable {K DdR : Type*} [Field K] [AddCommGroup DdR] [Module K DdR]

/-- Two decreasing Hodge filtrations coincide iff all filtration steps coincide. -/
theorem DecreasingFiltration.ext {F₁ F₂ : DecreasingFiltration K DdR}
    (h : ∀ i : ℤ, F₁.fil i = F₂.fil i) : F₁ = F₂ := by
  cases F₁
  cases F₂
  congr
  exact funext h
/-- Pointwise equality characterization for `DecreasingFiltration`. -/
theorem DecreasingFiltration.ext_iff {F₁ F₂ : DecreasingFiltration K DdR} :
    F₁ = F₂ ↔ ∀ i : ℤ, F₁.fil i = F₂.fil i := ⟨fun h i ↦ by rw [h], DecreasingFiltration.ext⟩
/-- Monotonicity $\mathrm{Fil}^{i+1} \le \mathrm{Fil}^i$ between consecutive Hodge steps. -/
theorem DecreasingFiltration.fil_succ_le (F : DecreasingFiltration K DdR) (i : ℤ) :
    F.fil (i + 1) ≤ F.fil i := F.antitone_fil (by omega)
/-- The Bloch–Kato cotangent subspace $\mathrm{Fil}^0 D_{\mathrm{dR}} \le D_{\mathrm{dR}}$. -/
def DecreasingFiltration.cotangentSubspace (F : DecreasingFiltration K DdR) : Submodule K DdR :=
  F.fil 0
/-- Simplification of `cotangentSubspace` to the degree-$0$ Hodge step `F.fil 0`. -/
@[scoped simp] theorem DecreasingFiltration.cotangentSubspace_eq (F : DecreasingFiltration K DdR) :
    F.cotangentSubspace = F.fil 0 := rfl
/-- Canonical projection $\pi_{\mathrm{tan}} : D_{\mathrm{dR}} \to_K D_{\mathrm{dR}} /
\mathrm{Fil}^0 D_{\mathrm{dR}}$ onto the de Rham tangent space $t_V$. -/
def DecreasingFiltration.tangentProj (F : DecreasingFiltration K DdR) :
    DdR →ₗ[K] DdR ⧸ F.fil 0 := (F.fil 0).mkQ
/-- Evaluation of `tangentProj` as the quotient class in `DdR ⧸ F.fil 0`. -/
theorem DecreasingFiltration.tangentProj_apply (F : DecreasingFiltration K DdR) (x : DdR) :
    F.tangentProj x = Submodule.Quotient.mk x := rfl
/-- A de Rham vector projects to zero in the tangent space iff it lies in $\mathrm{Fil}^0$. -/
theorem DecreasingFiltration.tangentProj_eq_zero_iff (F : DecreasingFiltration K DdR) (x : DdR) :
    F.tangentProj x = 0 ↔ x ∈ F.fil 0 := Submodule.Quotient.mk_eq_zero (F.fil 0)
/-- Surjectivity of the canonical tangent projection $\pi_{\mathrm{tan}}$. -/
theorem DecreasingFiltration.surjective_tangentProj (F : DecreasingFiltration K DdR) :
    Function.Surjective F.tangentProj := Submodule.mkQ_surjective (F.fil 0)
/-- Kernel identity $\ker(\pi_{\mathrm{tan}}) = \mathrm{Fil}^0 D_{\mathrm{dR}}$. -/
theorem DecreasingFiltration.ker_tangentProj (F : DecreasingFiltration K DdR) :
    LinearMap.ker F.tangentProj = F.fil 0 := Submodule.ker_mkQ (F.fil 0)
/-- The range of $\pi_{\mathrm{tan}}$ is the entire tangent space. -/
theorem DecreasingFiltration.range_tangentProj (F : DecreasingFiltration K DdR) :
    LinearMap.range F.tangentProj = ⊤ := Submodule.range_mkQ (F.fil 0)
/-- Exact cotangent–tangent dimension decomposition. -/
theorem DecreasingFiltration.finrank_cotangent_add_tangent [FiniteDimensional K DdR]
    (F : DecreasingFiltration K DdR) :
    Module.finrank K (F.fil 0) + Module.finrank K (DdR ⧸ F.fil 0) = Module.finrank K DdR := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank (F.fil 0)
/-- Multiplicity $\dim_K \mathrm{Fil}^i D_{\mathrm{dR}} - \dim_K \mathrm{Fil}^{i+1} D_{\mathrm{dR}}$
of the $i$-th graded Hodge–Tate piece. -/
noncomputable def DecreasingFiltration.hodgeWeightMult (F : DecreasingFiltration K DdR) (i : ℤ) :
    ℕ := Module.finrank K (F.fil i) - Module.finrank K (F.fil (i + 1))
/-- Monotonicity of finite dimensions along a decreasing Hodge filtration. -/
theorem DecreasingFiltration.finrank_fil_le [FiniteDimensional K DdR]
    (F : DecreasingFiltration K DdR) {i j : ℤ} (hij : i ≤ j) :
    Module.finrank K (F.fil j) ≤ Module.finrank K (F.fil i) :=
  Submodule.finrank_mono (F.antitone_fil hij)
/-- Additive step identity $\dim_K \mathrm{Fil}^i = \dim_K \mathrm{Fil}^{i+1} + m_i$. -/
theorem DecreasingFiltration.finrank_fil_eq_add_hodgeWeightMult [FiniteDimensional K DdR]
    (F : DecreasingFiltration K DdR) (i : ℤ) : Module.finrank K (F.fil i) =
      Module.finrank K (F.fil (i + 1)) + F.hodgeWeightMult i := by
  have hle : Module.finrank K (F.fil (i + 1)) ≤ Module.finrank K (F.fil i) :=
    F.finrank_fil_le (by omega)
  dsimp only [DecreasingFiltration.hodgeWeightMult]
  omega
/-- Telescoping sum of Hodge–Tate graded multiplicities over $n$ consecutive steps starting at $a$:
$\sum_{k < n} m_{a+k} = \dim_K \mathrm{Fil}^a D_{\mathrm{dR}} -
\dim_K \mathrm{Fil}^{a+n} D_{\mathrm{dR}}$. -/
theorem DecreasingFiltration.sum_hodgeWeightMult_range [FiniteDimensional K DdR]
    (F : DecreasingFiltration K DdR) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, F.hodgeWeightMult (a + k) =
      Module.finrank K (F.fil a) - Module.finrank K (F.fil (a + n)) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, tsub_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by omega
    rw [hsplit]
    have hle1 : Module.finrank K (F.fil (a + (k : ℤ))) ≤ Module.finrank K (F.fil a) :=
      F.finrank_fil_le (by omega)
    have hstep := F.finrank_fil_eq_add_hodgeWeightMult (a + (k : ℤ))
    omega
/-- Exhaustiveness of a decreasing filtration: $\mathrm{Fil}^a D_{\mathrm{dR}} = \top$. -/
def DecreasingFiltration.IsExhaustive (F : DecreasingFiltration K DdR) : Prop :=
  ∃ a : ℤ, F.fil a = ⊤
/-- Separatedness of a decreasing filtration: $\mathrm{Fil}^b D_{\mathrm{dR}} = \bot$. -/
def DecreasingFiltration.IsSeparated (F : DecreasingFiltration K DdR) : Prop := ∃ b : ℤ, F.fil b = ⊥
/-- Three-regime Hodge filtration concentrated around $n \in \mathbb{Z}$ with step $U$. -/
def DecreasingFiltration.stepAt (n : ℤ) (U : Submodule K DdR) : DecreasingFiltration K DdR where
  fil i := if i < n then ⊤ else if i = n then U else ⊥
  antitone_fil i j hij := by
    dsimp only
    by_cases hjn : j < n
    · have hin : i < n := lt_of_le_of_lt hij hjn
      simp [hin, hjn]
    · by_cases hin : i < n
      · simp [hin, hjn]
      · by_cases hjeq : j = n
        · have hieq : i = n := by omega
          simp [hieq, hjeq]
        · simp [hjn, hjeq]
/-- Evaluation of `stepAt n U` at its middle index $n$. -/
@[scoped simp] theorem DecreasingFiltration.stepAt_fil_self (n : ℤ) (U : Submodule K DdR) :
    (DecreasingFiltration.stepAt n U).fil n = U := by
  simp [DecreasingFiltration.stepAt]
/-- Evaluation of `stepAt n U` strictly below $n$. -/
theorem DecreasingFiltration.stepAt_fil_of_lt {n i : ℤ} (hi : i < n) (U : Submodule K DdR) :
    (DecreasingFiltration.stepAt n U).fil i = ⊤ := by
  simp [DecreasingFiltration.stepAt, hi]
/-- Evaluation of `stepAt n U` strictly above $n$. -/
theorem DecreasingFiltration.stepAt_fil_of_gt {n i : ℤ} (hi : n < i) (U : Submodule K DdR) :
    (DecreasingFiltration.stepAt n U).fil i = ⊥ := by
  have hnotlt : ¬ i < n := by omega
  have hne : i ≠ n := by omega
  simp [DecreasingFiltration.stepAt, hnotlt, hne]
/-- Every `stepAt n U` filtration is exhaustive. -/
theorem DecreasingFiltration.isExhaustive_stepAt (n : ℤ) (U : Submodule K DdR) :
    (DecreasingFiltration.stepAt n U).IsExhaustive :=
  ⟨n - 1, DecreasingFiltration.stepAt_fil_of_lt (by omega) U⟩
/-- Every `stepAt n U` filtration is separated. -/
theorem DecreasingFiltration.isSeparated_stepAt (n : ℤ) (U : Submodule K DdR) :
    (DecreasingFiltration.stepAt n U).IsSeparated :=
  ⟨n + 1, DecreasingFiltration.stepAt_fil_of_gt (by omega) U⟩

end FiltrationBasic

/-! ### 2. Crystalline Frobenius Operator $1 - \varphi$ and the Fredholm Dichotomy -/
section CrystallineFrobenius

variable {K Dcris : Type*} [Field K] [AddCommGroup Dcris] [Module K Dcris]

/-- Fontaine's crystalline operator $1 - \varphi : D_{\mathrm{cris}} \to_K D_{\mathrm{cris}}$. -/
def oneMinusPhi (phi : Dcris →ₗ[K] Dcris) : Dcris →ₗ[K] Dcris := LinearMap.id - phi
/-- Pointwise evaluation of `oneMinusPhi phi`. -/
theorem oneMinusPhi_apply (phi : Dcris →ₗ[K] Dcris) (x : Dcris) :
    oneMinusPhi phi x = x - phi x := rfl
/-- `oneMinusPhi` applied to the zero Frobenius operator is the identity. -/
@[scoped simp] theorem oneMinusPhi_zero_end : oneMinusPhi (0 : Dcris →ₗ[K] Dcris) = LinearMap.id :=
  sub_zero LinearMap.id
/-- `oneMinusPhi` applied to the identity Frobenius operator vanishes. -/
@[scoped simp] theorem oneMinusPhi_id : oneMinusPhi (LinearMap.id : Dcris →ₗ[K] Dcris) = 0 :=
  sub_self LinearMap.id
/-- The $\varphi = 1$ Frobenius-invariant subspace $D_{\mathrm{cris}}^{\varphi = 1} :=
\ker(1 - \varphi)$. -/
def phiFixedSubspace (phi : Dcris →ₗ[K] Dcris) : Submodule K Dcris :=
  LinearMap.ker (oneMinusPhi phi)
/-- An element lies in `phiFixedSubspace phi` iff $\varphi(x) = x$. -/
theorem mem_phiFixedSubspace_iff (phi : Dcris →ₗ[K] Dcris) (x : Dcris) :
    x ∈ phiFixedSubspace phi ↔ phi x = x := by
  rw [phiFixedSubspace, LinearMap.mem_ker, oneMinusPhi_apply, sub_eq_zero, eq_comm]
/-- For $\varphi = 0$, the $\varphi = 1$ fixed subspace is trivial. -/
@[scoped simp] theorem phiFixedSubspace_zero : phiFixedSubspace (0 : Dcris →ₗ[K] Dcris) = ⊥ := by
  rw [phiFixedSubspace, oneMinusPhi_zero_end, LinearMap.ker_id]
/-- For $\varphi = \mathrm{id}$, the $\varphi = 1$ fixed subspace is the whole module. -/
@[scoped simp]
theorem phiFixedSubspace_id : phiFixedSubspace (LinearMap.id : Dcris →ₗ[K] Dcris) = ⊤ := by
  rw [phiFixedSubspace, oneMinusPhi_id, LinearMap.ker_zero]
/-- Vanishing of $D_{\mathrm{cris}}^{\varphi = 1}$ is equivalent to injectivity of $1 - \varphi$. -/
theorem phiFixedSubspace_eq_bot_iff_injective (phi : Dcris →ₗ[K] Dcris) :
    phiFixedSubspace phi = ⊥ ↔ Function.Injective (oneMinusPhi phi) := LinearMap.ker_eq_bot
/-- Finite-dimensional rank-nullity decomposition for $1 - \varphi$. -/
theorem finrank_range_oneMinusPhi_add_phiFixedSubspace [FiniteDimensional K Dcris]
    (phi : Dcris →ₗ[K] Dcris) : Module.finrank K (LinearMap.range (oneMinusPhi phi)) +
      Module.finrank K (phiFixedSubspace phi) = Module.finrank K Dcris :=
  LinearMap.finrank_range_add_finrank_ker (oneMinusPhi phi)
/-- On finite-dimensional $D_{\mathrm{cris}}$, $1 - \varphi$ is surjective iff
$D_{\mathrm{cris}}^{\varphi = 1} = \bot$. -/
theorem surjective_oneMinusPhi_iff_phiFixedSubspace_eq_bot [FiniteDimensional K Dcris]
    (phi : Dcris →ₗ[K] Dcris) :
    Function.Surjective (oneMinusPhi phi) ↔ phiFixedSubspace phi = ⊥ := by
  rw [← LinearMap.range_eq_top]
  have hrn := finrank_range_oneMinusPhi_add_phiFixedSubspace phi
  constructor
  · intro htop
    rw [htop, finrank_top] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    exact Submodule.eq_top_of_finrank_eq hrn
/-- On finite-dimensional $D_{\mathrm{cris}}$, $1 - \varphi$ is bijective iff
$D_{\mathrm{cris}}^{\varphi = 1} = \bot$. -/
theorem bijective_oneMinusPhi_iff_phiFixedSubspace_eq_bot [FiniteDimensional K Dcris]
    (phi : Dcris →ₗ[K] Dcris) :
    Function.Bijective (oneMinusPhi phi) ↔ phiFixedSubspace phi = ⊥ := by
  rw [Function.Bijective, ← phiFixedSubspace_eq_bot_iff_injective,
    surjective_oneMinusPhi_iff_phiFixedSubspace_eq_bot, and_self]
/-- Linear automorphism $(1 - \varphi) : D_{\mathrm{cris}} \simeq_K D_{\mathrm{cris}}$ when
$D_{\mathrm{cris}}^{\varphi = 1} = \bot$. -/
noncomputable def oneMinusPhiEquiv [FiniteDimensional K Dcris] (phi : Dcris →ₗ[K] Dcris)
    (hphi : phiFixedSubspace phi = ⊥) : Dcris ≃ₗ[K] Dcris :=
  LinearEquiv.ofBijective (oneMinusPhi phi)
    ((bijective_oneMinusPhi_iff_phiFixedSubspace_eq_bot phi).mpr hphi)

end CrystallineFrobenius

/-! ### 3. Fontaine's Connecting Exact Sequence and Bloch–Kato Subspaces -/
/-- Fontaine's fundamental tangent–crystalline connecting complex attached to a $p$-adic Galois
representation $V$ over $K$ (Bloch and Kato 1990, Equation (3.8.4)). -/
structure BlochKatoComplex (K Dcris DdR H1 : Type*) [Field K]
    [AddCommGroup Dcris] [Module K Dcris]
    [AddCommGroup DdR] [Module K DdR]
    [AddCommGroup H1] [Module K H1] where
  /-- Decreasing Hodge filtration $\mathrm{Fil}^\bullet D_{\mathrm{dR}}(V)$. -/
  filtration : DecreasingFiltration K DdR
  /-- Crystalline Frobenius operator $\varphi : D_{\mathrm{cris}}(V) \to_K D_{\mathrm{cris}}(V)$. -/
  phi : Dcris →ₗ[K] Dcris
  /-- Comparison map $\iota_{\mathrm{cris}} : D_{\mathrm{cris}}(V) \to_K D_{\mathrm{dR}}(V)$. -/
  crisToDeRham : Dcris →ₗ[K] DdR
  /-- Fontaine–Bloch–Kato connecting homomorphism $\delta_{BK}$ into $H^1(V)$. -/
  connectingMap : (Dcris × (DdR ⧸ filtration.fil 0)) →ₗ[K] H1
  /-- De Rham local cohomology subspace $H^1_g(V) \le H^1(V)$. -/
  deRhamSubspace : Submodule K H1
  /-- Exactness $\ker(\delta_{BK}) = \mathrm{range}(1 - \varphi, \pi_{\mathrm{tan}} \circ
  \iota_{\mathrm{cris}})$. -/
  exact_connecting : LinearMap.ker connectingMap =
      LinearMap.range ((oneMinusPhi phi).prod (filtration.tangentProj.comp crisToDeRham))
  /-- Inclusion $H^1_f(V) = \mathrm{range}(\delta_{BK}) \le H^1_g(V)$. -/
  crystalline_le_deRham : LinearMap.range connectingMap ≤ deRhamSubspace
section BlochKatoSubspaces

variable {K Dcris DdR H1 : Type*} [Field K]
  [AddCommGroup Dcris] [Module K Dcris] [AddCommGroup DdR] [Module K DdR]
  [AddCommGroup H1] [Module K H1] (C : BlochKatoComplex K Dcris DdR H1)
/-- Fontaine's diagonal comparison morphism $\alpha_V : D_{\mathrm{cris}}(V) \to_K
D_{\mathrm{cris}}(V) \times t_V$. -/
def BlochKatoComplex.fontaineMap : Dcris →ₗ[K] Dcris × (DdR ⧸ C.filtration.fil 0) :=
  (oneMinusPhi C.phi).prod (C.filtration.tangentProj.comp C.crisToDeRham)
/-- Evaluation of `fontaineMap` as an ordered pair in $D_{\mathrm{cris}} \times t_V$. -/
theorem BlochKatoComplex.fontaineMap_apply (z : Dcris) :
    C.fontaineMap z = (oneMinusPhi C.phi z, C.filtration.tangentProj (C.crisToDeRham z)) := rfl
/-- Exactness $\delta_{BK}(\alpha_V(z)) = 0$ along Fontaine's fundamental sequence. -/
theorem BlochKatoComplex.connectingMap_fontaineMap (z : Dcris) :
    C.connectingMap (C.fontaineMap z) = 0 := by
  rw [← LinearMap.mem_ker, C.exact_connecting]
  exact ⟨z, rfl⟩
/-- The $G_K$-invariant cohomology model $H^0(V) := \ker(\alpha_V)$. -/
def BlochKatoComplex.invariantSubspace : Submodule K Dcris := LinearMap.ker C.fontaineMap
/-- An element of $D_{\mathrm{cris}}(V)$ lies in $H^0(V)$ iff $\varphi(z) = z$ and
$\iota_{\mathrm{cris}}(z) \in \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$. -/
theorem BlochKatoComplex.mem_invariantSubspace_iff (z : Dcris) :
    z ∈ C.invariantSubspace ↔ C.phi z = z ∧ C.crisToDeRham z ∈ C.filtration.fil 0 := by
  rw [BlochKatoComplex.invariantSubspace, LinearMap.mem_ker, C.fontaineMap_apply, Prod.mk_eq_zero]
  rw [← LinearMap.mem_ker, ← phiFixedSubspace, mem_phiFixedSubspace_iff]
  rw [C.filtration.tangentProj_eq_zero_iff]
/-- Inclusion $H^0(V) \le D_{\mathrm{cris}}(V)^{\varphi = 1}$. -/
theorem BlochKatoComplex.invariantSubspace_le_phiFixedSubspace :
    C.invariantSubspace ≤ phiFixedSubspace C.phi :=
  fun z hz ↦ (mem_phiFixedSubspace_iff C.phi z).mpr ((C.mem_invariantSubspace_iff z).mp hz).1
/-- The Bloch–Kato exponential homomorphism $\exp_{BK} : t_V \to_K H^1(V)$. -/
def BlochKatoComplex.blochKatoExp : (DdR ⧸ C.filtration.fil 0) →ₗ[K] H1 :=
  C.connectingMap.comp (LinearMap.inr K Dcris (DdR ⧸ C.filtration.fil 0))
/-- Evaluation of `blochKatoExp` via `connectingMap (0, q)`. -/
theorem BlochKatoComplex.blochKatoExp_apply (q : DdR ⧸ C.filtration.fil 0) :
    C.blochKatoExp q = C.connectingMap (0, q) := rfl
/-- Exponential subspace $H^1_e(V) := \mathrm{range}(\exp_{BK}) \le H^1(V)$. -/
def BlochKatoComplex.blochKatoE : Submodule K H1 := LinearMap.range C.blochKatoExp
/-- Crystalline finite subspace $H^1_f(V) := \mathrm{range}(\delta_{BK}) \le H^1(V)$. -/
def BlochKatoComplex.blochKatoF : Submodule K H1 := LinearMap.range C.connectingMap
/-- Geometric de Rham subspace $H^1_g(V) \le H^1(V)$. -/
def BlochKatoComplex.blochKatoG : Submodule K H1 := C.deRhamSubspace
/-- Simplification of `blochKatoG` to `deRhamSubspace`. -/
@[scoped simp] theorem BlochKatoComplex.blochKatoG_eq : C.blochKatoG = C.deRhamSubspace := rfl
/-- Inclusion $H^1_e(V) \le H^1_f(V)$ in the Bloch–Kato filtration on $H^1(V)$. -/
theorem BlochKatoComplex.blochKatoE_le_blochKatoF : C.blochKatoE ≤ C.blochKatoF := by
  rintro c ⟨q, rfl⟩
  exact ⟨(0, q), rfl⟩
/-- Inclusion $H^1_f(V) \le H^1_g(V)$ in the Bloch–Kato filtration on $H^1(V)$. -/
theorem BlochKatoComplex.blochKatoF_le_blochKatoG : C.blochKatoF ≤ C.blochKatoG :=
  C.crystalline_le_deRham
/-- Transitive inclusion $H^1_e(V) \le H^1_g(V)$. -/
theorem BlochKatoComplex.blochKatoE_le_blochKatoG : C.blochKatoE ≤ C.blochKatoG :=
  le_trans C.blochKatoE_le_blochKatoF C.blochKatoF_le_blochKatoG
/-- Exact description of $\ker(\exp_{BK})$ as the tangent image of
$D_{\mathrm{cris}}(V)^{\varphi = 1}$ (Bloch and Kato 1990, Corollary 3.8.4). -/
theorem BlochKatoComplex.ker_blochKatoExp_eq_map_phiFixedSubspace : LinearMap.ker C.blochKatoExp =
      (phiFixedSubspace C.phi).map (C.filtration.tangentProj.comp C.crisToDeRham) := by
  ext q
  rw [LinearMap.mem_ker, C.blochKatoExp_apply, ← LinearMap.mem_ker, C.exact_connecting]
  rw [LinearMap.mem_range, Submodule.mem_map]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩,
    fun ⟨z, hz1, hq⟩ ↦ ⟨z, Prod.ext hz1 hq⟩⟩
/-- When $D_{\mathrm{cris}}(V)^{\varphi = 1} = \bot$, $\exp_{BK}$ is injective. -/
theorem BlochKatoComplex.injective_blochKatoExp_of_phiFixedSubspace_eq_bot
    (hphi : phiFixedSubspace C.phi = ⊥) : Function.Injective C.blochKatoExp := by
  rw [← LinearMap.ker_eq_bot, C.ker_blochKatoExp_eq_map_phiFixedSubspace, hphi, Submodule.map_bot]
/-- Linear isomorphism $t_V \simeq_K H^1_e(V)$ induced by $\exp_{BK}$ when
$D_{\mathrm{cris}}(V)^{\varphi = 1} = \bot$. -/
noncomputable def BlochKatoComplex.blochKatoExpEquivE
    (hphi : phiFixedSubspace C.phi = ⊥) : (DdR ⧸ C.filtration.fil 0) ≃ₗ[K] C.blochKatoE :=
  LinearEquiv.ofInjective C.blochKatoExp (C.injective_blochKatoExp_of_phiFixedSubspace_eq_bot hphi)
/-- Whenever $1 - \varphi$ is surjective on $D_{\mathrm{cris}}(V)$, $H^1_e(V) = H^1_f(V)$. -/
theorem BlochKatoComplex.blochKatoE_eq_blochKatoF_of_surjective_oneMinusPhi
    (hsurj : Function.Surjective (oneMinusPhi C.phi)) : C.blochKatoE = C.blochKatoF := by
  refine le_antisymm C.blochKatoE_le_blochKatoF ?_
  rintro c ⟨⟨u, q⟩, rfl⟩
  obtain ⟨z, rfl⟩ := hsurj u
  refine ⟨q - C.filtration.tangentProj (C.crisToDeRham z), ?_⟩
  have hzero := C.connectingMap_fontaineMap z
  have hdecomp : (0, q - C.filtration.tangentProj (C.crisToDeRham z)) + C.fontaineMap z =
        (oneMinusPhi C.phi z, q) := by
    rw [C.fontaineMap_apply, Prod.mk_add_mk, zero_add, sub_add_cancel]
  have hmap := congrArg C.connectingMap hdecomp
  rw [map_add, hzero, add_zero] at hmap
  exact hmap
/-- Bloch–Kato Proposition 3.8 dimension formula
$\dim_K H^1_f(V) = \dim_K (D_{\mathrm{dR}}(V) / \mathrm{Fil}^0 D_{\mathrm{dR}}(V)) +
\dim_K H^0(V)$. -/
theorem BlochKatoComplex.finrank_blochKatoF_eq_tangent_add_invariant
    [FiniteDimensional K Dcris] [FiniteDimensional K DdR] : Module.finrank K C.blochKatoF =
      Module.finrank K (DdR ⧸ C.filtration.fil 0) + Module.finrank K C.invariantSubspace := by
  have halpha := LinearMap.finrank_range_add_finrank_ker C.fontaineMap
  have hdelta := LinearMap.finrank_range_add_finrank_ker C.connectingMap
  rw [C.exact_connecting] at hdelta
  change Module.finrank K C.blochKatoF + Module.finrank K (LinearMap.range C.fontaineMap) =
    Module.finrank K (Dcris × (DdR ⧸ C.filtration.fil 0)) at hdelta
  rw [Module.finrank_prod] at hdelta
  change Module.finrank K (LinearMap.range C.fontaineMap) +
    Module.finrank K C.invariantSubspace = Module.finrank K Dcris at halpha
  omega
/-- Equivalent de Rham dimension identity
$\dim_K H^1_f(V) + \dim_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V) =
\dim_K D_{\mathrm{dR}}(V) + \dim_K H^0(V)$. -/
theorem BlochKatoComplex.finrank_blochKatoF_add_filZero
    [FiniteDimensional K Dcris] [FiniteDimensional K DdR] :
    Module.finrank K C.blochKatoF + Module.finrank K (C.filtration.fil 0) =
      Module.finrank K DdR + Module.finrank K C.invariantSubspace := by
  have hf := C.finrank_blochKatoF_eq_tangent_add_invariant
  have ht := C.filtration.finrank_cotangent_add_tangent
  omega
/-- Dimension relation $\dim_K \ker(\exp_{BK}) + \dim_K H^0(V) =
\dim_K D_{\mathrm{cris}}(V)^{\varphi = 1}$. -/
theorem BlochKatoComplex.finrank_ker_blochKatoExp_add_invariant [FiniteDimensional K Dcris] :
    Module.finrank K (LinearMap.ker C.blochKatoExp) + Module.finrank K C.invariantSubspace =
      Module.finrank K (phiFixedSubspace C.phi) := by
  let f : phiFixedSubspace C.phi →ₗ[K] DdR ⧸ C.filtration.fil 0 :=
    (C.filtration.tangentProj.comp C.crisToDeRham).comp (phiFixedSubspace C.phi).subtype
  have hrange : LinearMap.range f = LinearMap.ker C.blochKatoExp := by
    rw [C.ker_blochKatoExp_eq_map_phiFixedSubspace]
    ext q
    simp [f, Submodule.mem_map]
  have hker_eq : (LinearMap.ker f).map (phiFixedSubspace C.phi).subtype = C.invariantSubspace := by
    ext z
    rw [Submodule.mem_map, C.mem_invariantSubspace_iff]
    constructor
    · rintro ⟨⟨w, hw⟩, hwf, rfl⟩
      exact ⟨(mem_phiFixedSubspace_iff C.phi w).mp hw,
        (C.filtration.tangentProj_eq_zero_iff (C.crisToDeRham w)).mp (LinearMap.mem_ker.mp hwf)⟩
    · rintro ⟨hphiz, hfilz⟩
      refine ⟨⟨z, (mem_phiFixedSubspace_iff C.phi z).mpr hphiz⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      exact (C.filtration.tangentProj_eq_zero_iff (C.crisToDeRham z)).mpr hfilz
  have hker_dim : Module.finrank K (LinearMap.ker f) = Module.finrank K C.invariantSubspace := by
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective (phiFixedSubspace C.phi).subtype
      (Submodule.injective_subtype (phiFixedSubspace C.phi)) (LinearMap.ker f)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hrn
  exact hrn
/-- Exact Bloch–Kato codimension identity between $H^1_e(V)$ and $H^1_f(V)$:
$\dim_K H^1_f(V) = \dim_K H^1_e(V) + \dim_K D_{\mathrm{cris}}(V)^{\varphi = 1}$. -/
theorem BlochKatoComplex.finrank_blochKatoF_eq_e_add_phiFixed
    [FiniteDimensional K Dcris] [FiniteDimensional K DdR] : Module.finrank K C.blochKatoF =
      Module.finrank K C.blochKatoE + Module.finrank K (phiFixedSubspace C.phi) := by
  have hexp := LinearMap.finrank_range_add_finrank_ker C.blochKatoExp
  change Module.finrank K C.blochKatoE + Module.finrank K (LinearMap.ker C.blochKatoExp) =
    Module.finrank K (DdR ⧸ C.filtration.fil 0) at hexp
  have hker := C.finrank_ker_blochKatoExp_add_invariant
  have hf := C.finrank_blochKatoF_eq_tangent_add_invariant
  omega
/-- Exact criterion for equality of the exponential and crystalline Bloch–Kato subspaces on
finite-dimensional Dieudonné modules:
$H^1_e(V) = H^1_f(V) \iff D_{\mathrm{cris}}(V)^{\varphi = 1} = \bot$. -/
theorem BlochKatoComplex.blochKatoE_eq_blochKatoF_iff
    [FiniteDimensional K Dcris] [FiniteDimensional K DdR] :
    C.blochKatoE = C.blochKatoF ↔ phiFixedSubspace C.phi = ⊥ := by
  have hcodim := C.finrank_blochKatoF_eq_e_add_phiFixed
  refine ⟨fun heq ↦ ?_, fun hbot ↦ ?_⟩
  · rw [heq] at hcodim
    exact Submodule.finrank_eq_zero.mp (by omega)
  · exact C.blochKatoE_eq_blochKatoF_of_surjective_oneMinusPhi
      ((surjective_oneMinusPhi_iff_phiFixedSubspace_eq_bot C.phi).mpr hbot)
/-- Canonical quotient projection $\pi_s : H^1(V) \to_K H^1_s(V) := H^1(V) / H^1_f(V)$. -/
def BlochKatoComplex.singularProj : H1 →ₗ[K] H1 ⧸ C.blochKatoF := C.blochKatoF.mkQ
/-- Vanishing in $H^1_s(V)$ holds iff the cohomology class lies in $H^1_f(V)$. -/
theorem BlochKatoComplex.singularProj_eq_zero_iff_mem_blochKatoF (c : H1) :
    C.singularProj c = 0 ↔ c ∈ C.blochKatoF := Submodule.Quotient.mk_eq_zero C.blochKatoF
/-- Nonvanishing in $H^1_s(V)$ holds iff the cohomology class lies outside $H^1_f(V)$. -/
theorem BlochKatoComplex.singularProj_ne_zero_iff_notMem_blochKatoF (c : H1) :
    C.singularProj c ≠ 0 ↔ c ∉ C.blochKatoF :=
  not_congr (C.singularProj_eq_zero_iff_mem_blochKatoF c)
/-- Every exponential class $\exp_{BK}(q) \in H^1_e(V)$ maps to zero in $H^1_s(V)$. -/
theorem BlochKatoComplex.singularProj_blochKatoExp (q : DdR ⧸ C.filtration.fil 0) :
    C.singularProj (C.blochKatoExp q) = 0 :=
  (C.singularProj_eq_zero_iff_mem_blochKatoF _).mpr (C.blochKatoE_le_blochKatoF ⟨q, rfl⟩)
/-- Surjectivity of $\pi_s : H^1(V) \to_K H^1_s(V)$. -/
theorem BlochKatoComplex.surjective_singularProj : Function.Surjective C.singularProj :=
  Submodule.mkQ_surjective C.blochKatoF
/-- Exactness $\ker(\pi_s) = H^1_f(V)$ of the crystalline–singular short exact sequence. -/
theorem BlochKatoComplex.ker_singularProj : LinearMap.ker C.singularProj = C.blochKatoF :=
  Submodule.ker_mkQ C.blochKatoF
/-- Dimension decomposition $\dim_K H^1_f(V) + \dim_K H^1_s(V) = \dim_K H^1(V)$. -/
theorem BlochKatoComplex.finrank_blochKatoF_add_singular [FiniteDimensional K H1] :
    Module.finrank K C.blochKatoF + Module.finrank K (H1 ⧸ C.blochKatoF) =
      Module.finrank K H1 := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank C.blochKatoF

end BlochKatoSubspaces

/-! ### 4. Local Tate Duality, De Rham Filtration Orthogonality, and Induced Perfect Pairings -/
/-- Local Tate and de Rham duality pairing between a representation complex $V$ (`prim`) and its
Kummer dual $V^*(1)$ (`dual`) following Bloch and Kato (1990, Proposition 3.8). -/
structure BlochKatoDuality (K Dcris DdR H1 DcrisDual DdRDual H1Dual : Type*)
    [Field K]
    [AddCommGroup Dcris] [Module K Dcris] [AddCommGroup DdR] [Module K DdR]
    [AddCommGroup H1] [Module K H1] [AddCommGroup DcrisDual] [Module K DcrisDual]
    [AddCommGroup DdRDual] [Module K DdRDual] [AddCommGroup H1Dual] [Module K H1Dual] where
  /-- Primary Fontaine–Bloch–Kato complex attached to $V$. -/
  prim : BlochKatoComplex K Dcris DdR H1
  /-- Kummer-dual Fontaine–Bloch–Kato complex attached to $V^*(1)$. -/
  dual : BlochKatoComplex K DcrisDual DdRDual H1Dual
  /-- Nondegenerate local Tate cup-product pairing $H^1(V) \times H^1(V^*(1)) \to K$. -/
  tatePairing : H1 →ₗ[K] H1Dual →ₗ[K] K
  /-- Nondegeneracy of the local Tate pairing. -/
  nondegenerate_tate : tatePairing.Nondegenerate
  /-- Nondegenerate de Rham pairing $D_{\mathrm{dR}}(V) \times D_{\mathrm{dR}}(V^*(1)) \to K$. -/
  deRhamPairing : DdR →ₗ[K] DdRDual →ₗ[K] K
  /-- Nondegeneracy of the de Rham pairing. -/
  nondegenerate_deRham : deRhamPairing.Nondegenerate
  /-- Exact Hodge orthogonality $(\mathrm{Fil}^0 D_{\mathrm{dR}}(V))^\perp =
  \mathrm{Fil}^0 D_{\mathrm{dR}}(V^*(1))$. -/
  orth_filZero :
    PadicHodge.pairingOrthRight deRhamPairing (prim.filtration.fil 0) = dual.filtration.fil 0
  /-- Bloch–Kato crystalline orthogonality $H^1_f(V)^\perp = H^1_f(V^*(1))$. -/
  orth_blochKatoF : PadicHodge.pairingOrthRight tatePairing prim.blochKatoF = dual.blochKatoF
  /-- Bloch–Kato orthogonality $H^1_g(V) = {}^\perp H^1_e(V^*(1))$. -/
  blochKatoG_eq_orth_dualE :
    prim.blochKatoG = PadicHodge.pairingOrthLeft tatePairing dual.blochKatoE
  /-- Dual Bloch–Kato orthogonality $H^1_g(V^*(1)) = H^1_e(V)^\perp$. -/
  dualBlochKatoG_eq_orth_primE :
    dual.blochKatoG = PadicHodge.pairingOrthRight tatePairing prim.blochKatoE
section InducedPairings

variable {K Dcris DdR H1 DcrisDual DdRDual H1Dual : Type*} [Field K]
  [AddCommGroup Dcris] [Module K Dcris] [AddCommGroup DdR] [Module K DdR]
  [AddCommGroup H1] [Module K H1] [AddCommGroup DcrisDual] [Module K DcrisDual]
  [AddCommGroup DdRDual] [Module K DdRDual] [AddCommGroup H1Dual] [Module K H1Dual]
  (D : BlochKatoDuality K Dcris DdR H1 DcrisDual DdRDual H1Dual)
/-- Vanishing of the de Rham pairing between $\mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ and
$\mathrm{Fil}^0 D_{\mathrm{dR}}(V^*(1))$. -/
theorem BlochKatoDuality.deRhamPairing_eq_zero_of_mem_filZero
    {x : DdR} (hx : x ∈ D.prim.filtration.fil 0)
    {y : DdRDual} (hy : y ∈ D.dual.filtration.fil 0) : D.deRhamPairing x y = 0 := by
  rw [← D.orth_filZero] at hy
  exact hy x hx
/-- Vanishing of the local Tate pairing between $H^1_f(V)$ and $H^1_f(V^*(1))$. -/
theorem BlochKatoDuality.tatePairing_eq_zero_of_mem_blochKatoF
    {c : H1} (hc : c ∈ D.prim.blochKatoF) {d : H1Dual} (hd : d ∈ D.dual.blochKatoF) :
    D.tatePairing c d = 0 := by
  rw [← D.orth_blochKatoF] at hd
  exact hd c hc
/-- Symmetric Hodge orthogonality $\mathrm{Fil}^0 D_{\mathrm{dR}}(V) =
{}^\perp(\mathrm{Fil}^0 D_{\mathrm{dR}}(V^*(1)))$. -/
theorem BlochKatoDuality.orthLeft_dual_filZero [FiniteDimensional K DdR] :
    PadicHodge.pairingOrthLeft D.deRhamPairing (D.dual.filtration.fil 0) =
      D.prim.filtration.fil 0 := by
  rw [← D.orth_filZero]
  exact @PadicHodge.pairingOrthLeft_pairingOrthRight _ _ _ _ _ _ _ _ D.deRhamPairing
    (PadicHodge.isPerfPair_of_nondegenerate D.nondegenerate_deRham) (D.prim.filtration.fil 0)
/-- Symmetric crystalline Tate orthogonality $H^1_f(V) = {}^\perp H^1_f(V^*(1))$. -/
theorem BlochKatoDuality.orthLeft_dual_blochKatoF [FiniteDimensional K H1] :
    PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF := by
  rw [← D.orth_blochKatoF]
  exact @PadicHodge.pairingOrthLeft_pairingOrthRight _ _ _ _ _ _ _ _ D.tatePairing
    (PadicHodge.isPerfPair_of_nondegenerate D.nondegenerate_tate) D.prim.blochKatoF
/-- Symmetric exponential/de Rham orthogonality $H^1_g(V)^\perp = H^1_e(V^*(1))$. -/
theorem BlochKatoDuality.orthRight_prim_blochKatoG [FiniteDimensional K H1] :
    PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoG = D.dual.blochKatoE := by
  rw [D.blochKatoG_eq_orth_dualE]
  exact @PadicHodge.pairingOrthRight_pairingOrthLeft _ _ _ _ _ _ _ _ D.tatePairing
    (PadicHodge.isPerfPair_of_nondegenerate D.nondegenerate_tate) D.dual.blochKatoE
/-- Induced bilinear pairing between $\mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ and
$t_{V^*(1)} = D_{\mathrm{dR}}(V^*(1)) / \mathrm{Fil}^0 D_{\mathrm{dR}}(V^*(1))$. -/
def BlochKatoDuality.cotangentTangentPairing :
    (D.prim.filtration.fil 0) →ₗ[K] (DdRDual ⧸ D.dual.filtration.fil 0) →ₗ[K] K where
  toFun ω :=
    (D.dual.filtration.fil 0).liftQ (D.deRhamPairing ω.1)
      (fun y hy ↦ D.deRhamPairing_eq_zero_of_mem_filZero ω.2 hy)
  map_add' ω₁ ω₂ := by
    apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (D.dual.filtration.fil 0) q
    exact D.deRhamPairing.map_add₂ ω₁.1 ω₂.1 y
  map_smul' r ω := by
    apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (D.dual.filtration.fil 0) q
    exact D.deRhamPairing.map_smul₂ r ω.1 y
/-- Evaluation of `cotangentTangentPairing` on a tangent projection `tangentProj y`. -/
theorem BlochKatoDuality.cotangentTangentPairing_tangentProj
    (ω : D.prim.filtration.fil 0) (y : DdRDual) :
    D.cotangentTangentPairing ω (D.dual.filtration.tangentProj y) = D.deRhamPairing ω.1 y := rfl
/-- Perfection of the induced cotangent–tangent pairing
$\mathrm{Fil}^0 D_{\mathrm{dR}}(V) \times t_{V^*(1)} \to K$. -/
theorem BlochKatoDuality.isPerfPair_cotangentTangentPairing [FiniteDimensional K DdR] :
    D.cotangentTangentPairing.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro ω hω
    apply Subtype.ext
    exact D.nondegenerate_deRham.1 ω.1
      (fun y ↦ DFunLike.congr_fun hω (D.dual.filtration.tangentProj y))
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, rfl⟩ := D.dual.filtration.surjective_tangentProj q
    rw [D.dual.filtration.tangentProj_eq_zero_iff, ← D.orth_filZero]
    exact fun x hx ↦ DFunLike.congr_fun hq ⟨x, hx⟩
/-- Nondegeneracy of `cotangentTangentPairing`. -/
theorem BlochKatoDuality.nondegenerate_cotangentTangentPairing [FiniteDimensional K DdR] :
    D.cotangentTangentPairing.Nondegenerate := D.isPerfPair_cotangentTangentPairing.nondegenerate
/-- Canonical linear equivalence $\mathrm{Fil}^0 D_{\mathrm{dR}}(V) \simeq_K t_{V^*(1)}^*$. -/
noncomputable def BlochKatoDuality.cotangentDualTangentEquiv [FiniteDimensional K DdR] :
    (D.prim.filtration.fil 0) ≃ₗ[K] Module.Dual K (DdRDual ⧸ D.dual.filtration.fil 0) :=
  LinearEquiv.ofBijective D.cotangentTangentPairing
    D.isPerfPair_cotangentTangentPairing.bijective_left
/-- Dimension equality $\dim_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V) = \dim_K t_{V^*(1)}$. -/
theorem BlochKatoDuality.finrank_prim_filZero_eq_dual_tangent [FiniteDimensional K DdR] :
    Module.finrank K (D.prim.filtration.fil 0) =
      Module.finrank K (DdRDual ⧸ D.dual.filtration.fil 0) := by
  rw [D.cotangentDualTangentEquiv.finrank_eq, Subspace.dual_finrank_eq]
/-- Induced bilinear Tate pairing $H^1_s(V) \times H^1_f(V^*(1)) \to K$. -/
def BlochKatoDuality.singularCrystallinePairing :
    (H1 ⧸ D.prim.blochKatoF) →ₗ[K] D.dual.blochKatoF →ₗ[K] K := D.prim.blochKatoF.liftQ
    { toFun := fun c ↦ (D.tatePairing c).comp D.dual.blochKatoF.subtype
      map_add' := fun _ _ ↦ by
        apply LinearMap.ext
        intro d
        simp
      map_smul' := fun _ _ ↦ by
        apply LinearMap.ext
        intro d
        simp }
    (fun c hc ↦ by
      apply LinearMap.ext
      intro d
      exact D.tatePairing_eq_zero_of_mem_blochKatoF hc d.2)
/-- Evaluation of `singularCrystallinePairing` on `[c] ∈ H^1_s(V)` and `d ∈ H^1_f(V^*(1))`. -/
theorem BlochKatoDuality.singularCrystallinePairing_singularProj (c : H1) (d : D.dual.blochKatoF) :
    D.singularCrystallinePairing (D.prim.singularProj c) d = D.tatePairing c d.1 := rfl
/-- Perfection of the induced singular–crystalline Tate pairing
$H^1_s(V) \times H^1_f(V^*(1)) \to K$. -/
theorem BlochKatoDuality.isPerfPair_singularCrystallinePairing [FiniteDimensional K H1] :
    D.singularCrystallinePairing.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨c, rfl⟩ := D.prim.surjective_singularProj q
    rw [D.prim.singularProj_eq_zero_iff_mem_blochKatoF, ← D.orthLeft_dual_blochKatoF]
    exact fun d hd ↦ DFunLike.congr_fun hq ⟨d, hd⟩
  · rw [injective_iff_map_eq_zero]
    intro d hd
    apply Subtype.ext
    exact D.nondegenerate_tate.2 d.1
      (fun c ↦ DFunLike.congr_fun hd (D.prim.singularProj c))
/-- Exact singular dimension identity $\dim_K H^1_s(V) = \dim_K H^1_f(V^*(1))$. -/
theorem BlochKatoDuality.finrank_singular_eq_dual_blochKatoF [FiniteDimensional K H1] :
    Module.finrank K (H1 ⧸ D.prim.blochKatoF) = Module.finrank K D.dual.blochKatoF := by
  let e := LinearEquiv.ofBijective D.singularCrystallinePairing
    D.isPerfPair_singularCrystallinePairing.bijective_left
  rw [e.finrank_eq, Subspace.dual_finrank_eq]
/-- General dimension formula $\dim_K H^1_s(V) = \dim_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V) +
\dim_K H^0(V^*(1))$. -/
theorem BlochKatoDuality.finrank_singular_eq_filZero_add_dual_invariant [FiniteDimensional K H1]
    [FiniteDimensional K DcrisDual] [FiniteDimensional K DdR] [FiniteDimensional K DdRDual] :
    Module.finrank K (H1 ⧸ D.prim.blochKatoF) =
      Module.finrank K (D.prim.filtration.fil 0) + Module.finrank K D.dual.invariantSubspace := by
  rw [D.finrank_singular_eq_dual_blochKatoF, D.dual.finrank_blochKatoF_eq_tangent_add_invariant,
    D.finrank_prim_filZero_eq_dual_tangent]

end InducedPairings

/-! ### 5. Fontaine's Dual Exponential Homomorphism $\exp^*$ -/
section DualExponential

variable {K Dcris DdR H1 DcrisDual DdRDual H1Dual : Type*} [Field K]
  [AddCommGroup Dcris] [Module K Dcris] [AddCommGroup DdR] [Module K DdR]
  [AddCommGroup H1] [Module K H1] [AddCommGroup DcrisDual] [Module K DcrisDual]
  [AddCommGroup DdRDual] [Module K DdRDual] [AddCommGroup H1Dual] [Module K H1Dual]
  (D : BlochKatoDuality K Dcris DdR H1 DcrisDual DdRDual H1Dual)
/-- Canonical linear map $H^1_s(V) \to_K t_{V^*(1)}^*$ sending $[c] \in H^1(V) / H^1_f(V)$ to
$\bar{y} \mapsto \langle c, \exp_{BK, V^*(1)}(\bar{y}) \rangle_{\mathrm{Tate}}$. -/
def BlochKatoDuality.dualExpFunctional :
    (H1 ⧸ D.prim.blochKatoF) →ₗ[K] Module.Dual K (DdRDual ⧸ D.dual.filtration.fil 0) :=
  D.prim.blochKatoF.liftQ
    { toFun := fun c ↦ (D.tatePairing c).comp D.dual.blochKatoExp
      map_add' := fun _ _ ↦ by
        apply LinearMap.ext
        intro q
        simp
      map_smul' := fun _ _ ↦ by
        apply LinearMap.ext
        intro q
        simp }
    (fun c hc ↦ by
      apply LinearMap.ext
      intro q
      exact D.tatePairing_eq_zero_of_mem_blochKatoF hc
        (D.dual.blochKatoE_le_blochKatoF ⟨q, rfl⟩))
/-- Evaluation of `dualExpFunctional` on `[c]` and a dual tangent element `q`. -/
theorem BlochKatoDuality.dualExpFunctional_singularProj
    (c : H1) (q : DdRDual ⧸ D.dual.filtration.fil 0) :
    D.dualExpFunctional (D.prim.singularProj c) q = D.tatePairing c (D.dual.blochKatoExp q) := rfl
/-- **Fontaine's / Bloch–Kato's dual exponential homomorphism**
$\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$, defined as the unique linear map
adjoint to $\exp_{BK, V^*(1)}$ under local Tate and de Rham duality (Kato 2004, Section 6). -/
noncomputable def BlochKatoDuality.dualExp [FiniteDimensional K DdR] :
    (H1 ⧸ D.prim.blochKatoF) →ₗ[K] D.prim.filtration.fil 0 :=
  D.cotangentDualTangentEquiv.symm.toLinearMap.comp D.dualExpFunctional
/-- Composite dual exponential homomorphism $\widetilde{\exp}^* := \exp^* \circ \pi_s :
H^1(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$. -/
noncomputable def BlochKatoDuality.dualExpTotal [FiniteDimensional K DdR] :
    H1 →ₗ[K] D.prim.filtration.fil 0 := D.dualExp.comp D.prim.singularProj
/-- Evaluation of `dualExpTotal` as `dualExp ∘ singularProj`. -/
theorem BlochKatoDuality.dualExpTotal_apply [FiniteDimensional K DdR] (c : H1) :
    D.dualExpTotal c = D.dualExp (D.prim.singularProj c) := rfl
/-- Fundamental cotangent–tangent adjointness identity for `dualExp` on any singular class `s`. -/
theorem BlochKatoDuality.cotangentTangentPairing_dualExp [FiniteDimensional K DdR]
    (s : H1 ⧸ D.prim.blochKatoF) (q : DdRDual ⧸ D.dual.filtration.fil 0) :
    D.cotangentTangentPairing (D.dualExp s) q = D.dualExpFunctional s q := by
  change D.cotangentDualTangentEquiv (D.cotangentDualTangentEquiv.symm (D.dualExpFunctional s)) q =
    D.dualExpFunctional s q
  rw [LinearEquiv.apply_symm_apply]
/-- Fundamental adjointness identity on $H^1(V)$ and the dual tangent space $t_{V^*(1)}$:
$\langle \exp^*(\pi_s(c)), \bar{y} \rangle_{\mathrm{dR}} =
\langle c, \exp_{BK, V^*(1)}(\bar{y}) \rangle_{\mathrm{Tate}}$. -/
theorem BlochKatoDuality.cotangentTangentPairing_dualExp_singularProj [FiniteDimensional K DdR]
    (c : H1) (q : DdRDual ⧸ D.dual.filtration.fil 0) :
    D.cotangentTangentPairing (D.dualExp (D.prim.singularProj c)) q =
      D.tatePairing c (D.dual.blochKatoExp q) :=
  D.cotangentTangentPairing_dualExp (D.prim.singularProj c) q
/-- Ambient de Rham adjointness identity for Fontaine's dual exponential homomorphism:
$\langle (\exp^*(\pi_s(c))).1, y \rangle_{\mathrm{dR}} =
\langle c, \exp_{BK, V^*(1)}(\pi_{\mathrm{tan}}(y)) \rangle_{\mathrm{Tate}}$. -/
theorem BlochKatoDuality.deRhamPairing_dualExp_singularProj [FiniteDimensional K DdR]
    (c : H1) (y : DdRDual) : D.deRhamPairing (D.dualExp (D.prim.singularProj c)).1 y =
      D.tatePairing c (D.dual.blochKatoExp (D.dual.filtration.tangentProj y)) :=
  D.cotangentTangentPairing_dualExp_singularProj c (D.dual.filtration.tangentProj y)
/-- Ambient de Rham adjointness identity for `dualExpTotal`. -/
theorem BlochKatoDuality.deRhamPairing_dualExpTotal [FiniteDimensional K DdR]
    (c : H1) (y : DdRDual) : D.deRhamPairing (D.dualExpTotal c).1 y =
      D.tatePairing c (D.dual.blochKatoExp (D.dual.filtration.tangentProj y)) :=
  D.deRhamPairing_dualExp_singularProj c y
/-- **Uniqueness of Fontaine's dual exponential**: any $K$-linear map
$f : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ satisfying the de Rham–Tate adjointness
identity coincides with `D.dualExp`. -/
theorem BlochKatoDuality.eq_dualExp_of_adjoint [FiniteDimensional K DdR]
    (f : (H1 ⧸ D.prim.blochKatoF) →ₗ[K] D.prim.filtration.fil 0)
    (hadj : ∀ (c : H1) (y : DdRDual),
      D.deRhamPairing (f (D.prim.singularProj c)).1 y =
        D.tatePairing c (D.dual.blochKatoExp (D.dual.filtration.tangentProj y))) :
    f = D.dualExp := by
  apply LinearMap.ext
  intro s
  obtain ⟨c, rfl⟩ := D.prim.surjective_singularProj s
  apply D.cotangentDualTangentEquiv.injective
  apply LinearMap.ext
  intro q
  obtain ⟨y, rfl⟩ := D.dual.filtration.surjective_tangentProj q
  change D.deRhamPairing (f (D.prim.singularProj c)).1 y =
    D.deRhamPairing (D.dualExp (D.prim.singularProj c)).1 y
  rw [hadj c y, D.deRhamPairing_dualExp_singularProj c y]
/-- Vanishing of $\widetilde{\exp}^*$ on the crystalline subspace $H^1_f(V)$. -/
theorem BlochKatoDuality.dualExpTotal_eq_zero_of_mem_blochKatoF [FiniteDimensional K DdR]
    {c : H1} (hc : c ∈ D.prim.blochKatoF) : D.dualExpTotal c = 0 := by
  rw [D.dualExpTotal_apply, (D.prim.singularProj_eq_zero_iff_mem_blochKatoF c).mpr hc, map_zero]
/-- Vanishing of $\widetilde{\exp}^*$ on the exponential subspace $H^1_e(V)$. -/
theorem BlochKatoDuality.dualExpTotal_eq_zero_of_mem_blochKatoE [FiniteDimensional K DdR]
    {c : H1} (hc : c ∈ D.prim.blochKatoE) : D.dualExpTotal c = 0 :=
  D.dualExpTotal_eq_zero_of_mem_blochKatoF (D.prim.blochKatoE_le_blochKatoF hc)
/-- Exact kernel characterization on $H^1(V)$: $\ker(\widetilde{\exp}^*) = H^1_g(V)$. -/
theorem BlochKatoDuality.ker_dualExpTotal_eq_blochKatoG [FiniteDimensional K DdR] :
    LinearMap.ker D.dualExpTotal = D.prim.blochKatoG := by
  ext c
  rw [LinearMap.mem_ker, D.dualExpTotal_apply, D.blochKatoG_eq_orth_dualE,
    PadicHodge.mem_pairingOrthLeft_iff]
  constructor
  · intro h0 d hd
    obtain ⟨q, rfl⟩ := hd
    rw [← D.cotangentTangentPairing_dualExp_singularProj c q, h0, map_zero, LinearMap.zero_apply]
  · intro horth
    apply D.cotangentDualTangentEquiv.injective
    rw [map_zero]
    apply LinearMap.ext
    intro q
    change D.cotangentTangentPairing (D.dualExp (D.prim.singularProj c)) q = 0
    rw [D.cotangentTangentPairing_dualExp_singularProj c q]
    exact horth (D.dual.blochKatoExp q) ⟨q, rfl⟩
/-- Exact kernel characterization on the singular quotient $H^1_s(V)$:
$\ker(\exp^*) = \pi_s(H^1_g(V)) = H^1_g(V) / H^1_f(V)$. -/
theorem BlochKatoDuality.ker_dualExp_eq_map_blochKatoG [FiniteDimensional K DdR] :
    LinearMap.ker D.dualExp = D.prim.blochKatoG.map D.prim.singularProj := by
  ext s
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hs
    obtain ⟨c, rfl⟩ := D.prim.surjective_singularProj s
    refine ⟨c, ?_, rfl⟩
    rw [← D.ker_dualExpTotal_eq_blochKatoG, LinearMap.mem_ker, D.dualExpTotal_apply]
    exact hs
  · rintro ⟨c, hc, rfl⟩
    rw [← D.ker_dualExpTotal_eq_blochKatoG, LinearMap.mem_ker, D.dualExpTotal_apply] at hc
    exact hc
/-- Fontaine's dual exponential $\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ is
injective iff $H^1_g(V) = H^1_f(V)$. -/
theorem BlochKatoDuality.injective_dualExp_iff_blochKatoG_eq_blochKatoF [FiniteDimensional K DdR] :
    Function.Injective D.dualExp ↔ D.prim.blochKatoG = D.prim.blochKatoF := by
  rw [← LinearMap.ker_eq_bot, D.ker_dualExp_eq_map_blochKatoG]
  constructor
  · intro hbot
    refine le_antisymm ?_ D.prim.blochKatoF_le_blochKatoG
    intro c hc
    have hmem : D.prim.singularProj c ∈ D.prim.blochKatoG.map D.prim.singularProj := ⟨c, hc, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (D.prim.singularProj_eq_zero_iff_mem_blochKatoF c).mp hmem
  · intro heq
    rw [heq]
    ext s
    rw [Submodule.mem_map, Submodule.mem_bot]
    exact ⟨fun ⟨c, hc, hs⟩ ↦ hs ▸ (D.prim.singularProj_eq_zero_iff_mem_blochKatoF c).mpr hc,
      fun hs ↦ hs ▸ ⟨0, D.prim.blochKatoF.zero_mem, map_zero D.prim.singularProj⟩⟩
/-- By Tate double orthogonality, $H^1_g(V) = H^1_f(V)$ iff $H^1_e(V^*(1)) = H^1_f(V^*(1))$. -/
theorem BlochKatoDuality.blochKatoG_eq_blochKatoF_iff_dual_blochKatoE_eq_blochKatoF
    [FiniteDimensional K H1] :
    D.prim.blochKatoG = D.prim.blochKatoF ↔ D.dual.blochKatoE = D.dual.blochKatoF :=
  ⟨fun heq ↦ by rw [← D.orthRight_prim_blochKatoG, heq, D.orth_blochKatoF],
    fun hdual ↦ by rw [D.blochKatoG_eq_orth_dualE, hdual, D.orthLeft_dual_blochKatoF]⟩
/-- Injectivity of $\exp^*$ is equivalent to equality $H^1_e(V^*(1)) = H^1_f(V^*(1))$ on the Kummer
dual representation. -/
theorem BlochKatoDuality.injective_dualExp_iff_dual_blochKatoE_eq_blochKatoF
    [FiniteDimensional K H1] [FiniteDimensional K DdR] :
    Function.Injective D.dualExp ↔ D.dual.blochKatoE = D.dual.blochKatoF :=
  (D.injective_dualExp_iff_blochKatoG_eq_blochKatoF).trans
    D.blochKatoG_eq_blochKatoF_iff_dual_blochKatoE_eq_blochKatoF
/-- Injectivity of $\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ is equivalent to the
non-exceptional crystalline condition $D_{\mathrm{cris}}(V^*(1))^{\varphi = 1} = \bot$. -/
theorem BlochKatoDuality.injective_dualExp_iff_dual_phiFixed_eq_bot
    [FiniteDimensional K H1] [FiniteDimensional K DdR]
    [FiniteDimensional K DcrisDual] [FiniteDimensional K DdRDual] :
    Function.Injective D.dualExp ↔ phiFixedSubspace D.dual.phi = ⊥ :=
  (D.injective_dualExp_iff_dual_blochKatoE_eq_blochKatoF).trans D.dual.blochKatoE_eq_blochKatoF_iff
/-- Under $H^1_e(V^*(1)) = H^1_f(V^*(1))$, a cohomology class $c \in H^1(V)$ has vanishing dual
exponential iff $c \in H^1_f(V)$. -/
theorem BlochKatoDuality.dualExp_singularProj_eq_zero_iff_mem_blochKatoF
    [FiniteDimensional K H1] [FiniteDimensional K DdR]
    (hef : D.dual.blochKatoE = D.dual.blochKatoF) (c : H1) :
    D.dualExp (D.prim.singularProj c) = 0 ↔ c ∈ D.prim.blochKatoF := by
  have hinj : Function.Injective D.dualExp :=
    D.injective_dualExp_iff_dual_blochKatoE_eq_blochKatoF.mpr hef
  rw [← map_zero D.dualExp, hinj.eq_iff, D.prim.singularProj_eq_zero_iff_mem_blochKatoF]
/-- Exact annihilator of $\mathrm{range}(\exp^*) \le \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ in the dual
tangent space $t_{V^*(1)}$: $\mathrm{range}(\exp^*)^\perp = \ker(\exp_{BK, V^*(1)})$. -/
theorem BlochKatoDuality.orth_range_dualExp_eq_ker_dual_exp [FiniteDimensional K DdR] :
    PadicHodge.pairingOrthRight D.cotangentTangentPairing (LinearMap.range D.dualExp) =
      LinearMap.ker D.dual.blochKatoExp := by
  ext q
  rw [PadicHodge.mem_pairingOrthRight_iff, LinearMap.mem_ker]
  constructor
  · intro horth
    refine D.nondegenerate_tate.2 (D.dual.blochKatoExp q) (fun c ↦ ?_)
    rw [← D.cotangentTangentPairing_dualExp_singularProj c q]
    exact horth (D.dualExp (D.prim.singularProj c)) ⟨D.prim.singularProj c, rfl⟩
  · intro hq ω hω
    obtain ⟨s, rfl⟩ := hω
    obtain ⟨c, rfl⟩ := D.prim.surjective_singularProj s
    rw [D.cotangentTangentPairing_dualExp_singularProj c q, hq, map_zero]
/-- Surjectivity of $\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ is equivalent to
injectivity of $\exp_{BK, V^*(1)} : t_{V^*(1)} \to_K H^1(V^*(1))$. -/
theorem BlochKatoDuality.surjective_dualExp_iff_injective_dual_exp [FiniteDimensional K DdR] :
    Function.Surjective D.dualExp ↔ Function.Injective D.dual.blochKatoExp := by
  rw [← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot, ← D.orth_range_dualExp_eq_ker_dual_exp]
  constructor
  · intro htop
    rw [htop]
    ext q
    rw [PadicHodge.mem_pairingOrthRight_iff, Submodule.mem_bot]
    exact ⟨fun hq ↦ D.nondegenerate_cotangentTangentPairing.2 q (fun ω ↦ hq ω trivial),
      fun hq ω _ ↦ hq ▸ map_zero (D.cotangentTangentPairing ω)⟩
  · intro hbot
    have hlr := @PadicHodge.pairingOrthLeft_pairingOrthRight _ _ _ _ _ _ _ _
      D.cotangentTangentPairing D.isPerfPair_cotangentTangentPairing (LinearMap.range D.dualExp)
    rw [← hlr, hbot, PadicHodge.pairingOrthLeft_bot]
/-- **Master Bijectivity Criterion for Fontaine's Dual Exponential**:
$\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ is bijective if and only if
$H^1_e(V^*(1)) = H^1_f(V^*(1))$ and $\exp_{BK, V^*(1)}$ is injective. -/
theorem BlochKatoDuality.bijective_dualExp_iff [FiniteDimensional K H1] [FiniteDimensional K DdR] :
    Function.Bijective D.dualExp ↔
      D.dual.blochKatoE = D.dual.blochKatoF ∧ Function.Injective D.dual.blochKatoExp := by
  rw [Function.Bijective, D.injective_dualExp_iff_dual_blochKatoE_eq_blochKatoF,
    D.surjective_dualExp_iff_injective_dual_exp]
/-- **Non-Exceptional Dual Exponential Isomorphism Theorem**: when
$D_{\mathrm{cris}}(V^*(1))^{\varphi = 1} = \bot$, Fontaine's dual exponential
$\exp^* : H^1_s(V) \to_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$ is automatically bijective. -/
theorem BlochKatoDuality.bijective_dualExp_of_dual_phiFixed_eq_bot
    [FiniteDimensional K H1] [FiniteDimensional K DdR]
    [FiniteDimensional K DcrisDual] [FiniteDimensional K DdRDual]
    (hphi : phiFixedSubspace D.dual.phi = ⊥) : Function.Bijective D.dualExp :=
  D.bijective_dualExp_iff.mpr
    ⟨D.dual.blochKatoE_eq_blochKatoF_iff.mpr hphi,
      D.dual.injective_blochKatoExp_of_phiFixedSubspace_eq_bot hphi⟩
/-- Canonical linear equivalence $\exp^* : H^1_s(V) \simeq_K \mathrm{Fil}^0 D_{\mathrm{dR}}(V)$
under the non-exceptional crystalline condition $D_{\mathrm{cris}}(V^*(1))^{\varphi = 1} = \bot$. -/
noncomputable def BlochKatoDuality.dualExpEquiv [FiniteDimensional K H1] [FiniteDimensional K DdR]
    [FiniteDimensional K DcrisDual] [FiniteDimensional K DdRDual]
    (hphi : phiFixedSubspace D.dual.phi = ⊥) :
    (H1 ⧸ D.prim.blochKatoF) ≃ₗ[K] D.prim.filtration.fil 0 :=
  LinearEquiv.ofBijective D.dualExp (D.bijective_dualExp_of_dual_phiFixed_eq_bot hphi)

end DualExponential

/-! ### 6. Classical Archetypes over $\mathbb{Q}$ and Exceptional-Zero Sharpness -/
section ClassicalArchetypes

/-- Hodge filtration of $\mathbb{Q}_p(0)$: $\mathrm{Fil}^0 = \top$, $\mathrm{Fil}^1 = \bot$. -/
def tateZeroFiltration : DecreasingFiltration ℚ ℚ := DecreasingFiltration.stepAt 0 ⊤
/-- Hodge filtration of $\mathbb{Q}_p(1)$: $\mathrm{Fil}^{-1} = \top$, $\mathrm{Fil}^0 = \bot$. -/
def tateOneFiltration : DecreasingFiltration ℚ ℚ := DecreasingFiltration.stepAt (-1) ⊤
/-- Constant unseparated filtration $\mathrm{Fil}^i = \top$ on $\mathbb{Q}$ for all $i$. -/
def constTopFiltration : DecreasingFiltration ℚ ℚ where
  fil _ := ⊤
  antitone_fil _ _ _ := le_rfl
/-- Distinctness of the $\mathbb{Q}_p(0)$ and $\mathbb{Q}_p(1)$ Hodge filtrations. -/
theorem tateZeroFiltration_ne_tateOneFiltration : tateZeroFiltration ≠ tateOneFiltration := by
  intro heq
  have h0 : tateZeroFiltration.fil 0 = tateOneFiltration.fil 0 := by rw [heq]
  have htop : tateZeroFiltration.fil 0 = ⊤ := DecreasingFiltration.stepAt_fil_self 0 ⊤
  have hbot : tateOneFiltration.fil 0 = ⊥ := DecreasingFiltration.stepAt_fil_of_gt (by omega) ⊤
  rw [htop, hbot] at h0
  exact top_ne_bot h0
/-- Exhaustiveness of `tateZeroFiltration`. -/
theorem isExhaustive_tateZeroFiltration : DecreasingFiltration.IsExhaustive tateZeroFiltration :=
  DecreasingFiltration.isExhaustive_stepAt 0 ⊤
/-- Exhaustiveness of `tateOneFiltration`. -/
theorem isExhaustive_tateOneFiltration : DecreasingFiltration.IsExhaustive tateOneFiltration :=
  DecreasingFiltration.isExhaustive_stepAt (-1) ⊤
/-- Separatedness of `tateZeroFiltration`. -/
theorem isSeparated_tateZeroFiltration : DecreasingFiltration.IsSeparated tateZeroFiltration :=
  DecreasingFiltration.isSeparated_stepAt 0 ⊤
/-- Separatedness of `tateOneFiltration`. -/
theorem isSeparated_tateOneFiltration : DecreasingFiltration.IsSeparated tateOneFiltration :=
  DecreasingFiltration.isSeparated_stepAt (-1) ⊤
/-- Sharpness witness: `constTopFiltration` is exhaustive yet not separated. -/
theorem isExhaustive_and_not_isSeparated_constTopFiltration :
    DecreasingFiltration.IsExhaustive constTopFiltration ∧
      ¬ DecreasingFiltration.IsSeparated constTopFiltration :=
  ⟨⟨0, rfl⟩, fun ⟨_, hb⟩ ↦ top_ne_bot hb⟩
/-- Modular Hodge line $\mathbb{Q} \cdot (1, 0) \le \mathbb{Q} \times \mathbb{Q}$. -/
def modularHodgeLine : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
/-- Membership in `modularHodgeLine` holds iff the second coordinate vanishes. -/
theorem mem_modularHodgeLine_iff (v : ℚ × ℚ) : v ∈ modularHodgeLine ↔ v.2 = 0 := Iff.rfl
/-- Weight-$2$ modular Hodge filtration on $\mathbb{Q} \times \mathbb{Q}$. -/
def modularPlaneFiltration : DecreasingFiltration ℚ (ℚ × ℚ) :=
  DecreasingFiltration.stepAt 0 modularHodgeLine
/-- Tangent coordinate on $\mathbb{Q} / \mathrm{Fil}^0(\mathbb{Q}_p(1)) \cong \mathbb{Q}$. -/
def tateOneTangentCoord : (ℚ ⧸ tateOneFiltration.fil 0) →ₗ[ℚ] ℚ :=
  (tateOneFiltration.fil 0).liftQ LinearMap.id
    (fun x hx ↦ by
      have hbot : tateOneFiltration.fil 0 = ⊥ := DecreasingFiltration.stepAt_fil_of_gt (by omega) ⊤
      rw [hbot, Submodule.mem_bot] at hx
      simp [hx])
/-- Evaluation of `tateOneTangentCoord` on `tangentProj x`. -/
theorem tateOneTangentCoord_tangentProj (x : ℚ) :
    tateOneTangentCoord (tateOneFiltration.tangentProj x) = x := rfl
/-- Second-coordinate linear functional on $(\mathbb{Q} \times \mathbb{Q}) / \mathrm{Fil}^0$. -/
def modularTangentCoord : ((ℚ × ℚ) ⧸ modularPlaneFiltration.fil 0) →ₗ[ℚ] ℚ :=
  (modularPlaneFiltration.fil 0).liftQ (LinearMap.snd ℚ ℚ ℚ)
    (fun v hv ↦ by
      have hm : modularPlaneFiltration.fil 0 = modularHodgeLine :=
        DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
      rw [hm] at hv
      exact hv)
/-- Evaluation of `modularTangentCoord` on a tangent projection `tangentProj v`. -/
theorem modularTangentCoord_tangentProj (v : ℚ × ℚ) :
    modularTangentCoord (modularPlaneFiltration.tangentProj v) = v.2 := rfl
/-- Standard symplectic bilinear form $\langle (x_1, x_2), (y_1, y_2) \rangle = x_1 y_2 - x_2 y_1$
on $\mathbb{Q} \times \mathbb{Q}$. -/
def symplecticPlanePairing : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun u :=
    { toFun := fun v ↦ u.1 * v.2 - u.2 * v.1
      map_add' := fun v w ↦ by
        dsimp
        ring
      map_smul' := fun r v ↦ by
        dsimp
        ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    dsimp
    ring
  map_smul' r u := by
    apply LinearMap.ext
    intro v
    dsimp
    ring
/-- Nondegeneracy of `symplecticPlanePairing` on $\mathbb{Q} \times \mathbb{Q}$. -/
theorem nondegenerate_symplecticPlanePairing : symplecticPlanePairing.Nondegenerate := by
  constructor
  · intro u hu
    have h1 : u.1 * (0 : ℚ) - u.2 * 1 = 0 := hu (1, 0)
    have h2 : u.1 * (1 : ℚ) - u.2 * 0 = 0 := hu (0, 1)
    exact Prod.ext (show u.1 = 0 by linarith) (show u.2 = 0 by linarith)
  · intro v hv
    have h1 : (1 : ℚ) * v.2 - 0 * v.1 = 0 := hv (1, 0)
    have h2 : (0 : ℚ) * v.2 - 1 * v.1 = 0 := hv (0, 1)
    exact Prod.ext (show v.1 = 0 by linarith) (show v.2 = 0 by linarith)
/-- Exact Lagrangian self-orthogonality of `modularHodgeLine` under `symplecticPlanePairing`. -/
theorem orthRight_modularHodgeLine :
    PadicHodge.pairingOrthRight symplecticPlanePairing modularHodgeLine = modularHodgeLine := by
  ext v
  rw [PadicHodge.mem_pairingOrthRight_iff, mem_modularHodgeLine_iff]
  refine ⟨fun hv ↦ ?_, fun hv2 u hu ↦ ?_⟩
  · have h1 : (1 : ℚ) * v.2 - 0 * v.1 = 0 := hv (1, 0) rfl
    linarith
  · have hu2 : u.2 = 0 := hu
    change u.1 * v.2 - u.2 * v.1 = 0
    rw [hv2, hu2]
    ring
/-- Symmetric left Lagrangian self-orthogonality of `modularHodgeLine`. -/
theorem orthLeft_modularHodgeLine :
    PadicHodge.pairingOrthLeft symplecticPlanePairing modularHodgeLine = modularHodgeLine := by
  ext u
  rw [PadicHodge.mem_pairingOrthLeft_iff, mem_modularHodgeLine_iff]
  refine ⟨fun hu ↦ ?_, fun hu2 v hv ↦ ?_⟩
  · have h1 : u.1 * (0 : ℚ) - u.2 * 1 = 0 := hu (1, 0) rfl
    linarith
  · have hv2 : v.2 = 0 := hv
    change u.1 * v.2 - u.2 * v.1 = 0
    rw [hu2, hv2]
    ring
/-- Bloch–Kato complex modelling $V = \mathbb{Q}_p(0)$ on $\mathbb{Q}$. -/
def tateZeroComplex : BlochKatoComplex ℚ ℚ ℚ (ℚ × ℚ) where
  filtration := tateZeroFiltration
  phi := LinearMap.id
  crisToDeRham := LinearMap.id
  connectingMap := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ (ℚ ⧸ tateZeroFiltration.fil 0))
  deRhamSubspace := modularHodgeLine
  exact_connecting := by
    ext ⟨u, q⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hfil : tateZeroFiltration.fil 0 = ⊤ := DecreasingFiltration.stepAt_fil_self 0 ⊤
    have hq : q = 0 := by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [hfil]
      trivial
    refine ⟨fun hu ↦ ⟨0, Prod.ext ?_ hq.symm⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hu0 : u = 0 := congrArg Prod.fst hu
      simp [hu0]
    · have hu0 : u = 0 := by simpa using (congrArg Prod.fst hz).symm
      simp [hu0]
  crystalline_le_deRham := by
    rintro _ ⟨_, rfl⟩
    rfl
/-- Bloch–Kato complex modelling $V = \mathbb{Q}_p(1)$ on $\mathbb{Q}$ with
$\varphi = \frac{1}{2}\mathrm{id}$. -/
def tateOneComplex : BlochKatoComplex ℚ ℚ ℚ (ℚ × ℚ) where
  filtration := tateOneFiltration
  phi := (1 / 2 : ℚ) • LinearMap.id
  crisToDeRham := LinearMap.id
  connectingMap :=
    (LinearMap.inl ℚ ℚ ℚ).comp
      (tateOneTangentCoord.comp (LinearMap.snd ℚ ℚ (ℚ ⧸ tateOneFiltration.fil 0)) -
        (2 : ℚ) • LinearMap.fst ℚ ℚ (ℚ ⧸ tateOneFiltration.fil 0))
  deRhamSubspace := ⊤
  exact_connecting := by
    ext ⟨u, q⟩
    obtain ⟨x, rfl⟩ := tateOneFiltration.surjective_tangentProj q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hx : x - 2 * u = 0 := congrArg Prod.fst h0
      have hux : 2 * u = x := by linarith
      refine ⟨2 * u, Prod.ext ?_ (congrArg tateOneFiltration.tangentProj hux)⟩
      change 2 * u - (1 / 2 : ℚ) * (2 * u) = u
      ring
    · rintro ⟨z, hz⟩
      have hz1 : z - (1 / 2 : ℚ) * z = u := congrArg Prod.fst hz
      have hz2 : tateOneTangentCoord (tateOneFiltration.tangentProj z) =
          tateOneTangentCoord (tateOneFiltration.tangentProj x) :=
        congrArg (fun p ↦ tateOneTangentCoord p.2) hz
      rw [tateOneTangentCoord_tangentProj, tateOneTangentCoord_tangentProj] at hz2
      exact Prod.ext (show x - 2 * u = 0 by linarith) rfl
  crystalline_le_deRham := fun _ _ ↦ trivial
/-- Distinctness of `tateZeroComplex` and `tateOneComplex`. -/
theorem tateZeroComplex_ne_tateOneComplex : tateZeroComplex ≠ tateOneComplex :=
  fun heq ↦ tateZeroFiltration_ne_tateOneFiltration (congrArg BlochKatoComplex.filtration heq)
/-- Good-prime weight-$2$ modular Bloch–Kato complex on $\mathbb{Q}^2$ with crystalline Frobenius
$\varphi(x_1, x_2) = (\frac{1}{2} x_1, \frac{1}{3} x_2)$. -/
def modularGoodComplex : BlochKatoComplex ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  filtration := modularPlaneFiltration
  phi := LinearMap.prodMap ((1 / 2 : ℚ) • LinearMap.id) ((1 / 3 : ℚ) • LinearMap.id)
  crisToDeRham := LinearMap.id
  connectingMap :=
    (LinearMap.inl ℚ ℚ ℚ).comp
      (modularTangentCoord.comp
        (LinearMap.snd ℚ (ℚ × ℚ) ((ℚ × ℚ) ⧸ modularPlaneFiltration.fil 0)) -
        (3 / 2 : ℚ) • ((LinearMap.snd ℚ ℚ ℚ).comp
          (LinearMap.fst ℚ (ℚ × ℚ) ((ℚ × ℚ) ⧸ modularPlaneFiltration.fil 0))))
  deRhamSubspace := modularHodgeLine
  exact_connecting := by
    ext ⟨u, q⟩
    obtain ⟨x, rfl⟩ := modularPlaneFiltration.surjective_tangentProj q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hcoord : x.2 - (3 / 2 : ℚ) * u.2 = 0 := congrArg Prod.fst h0
      refine ⟨(2 * u.1, (3 / 2 : ℚ) * u.2), Prod.ext ?_ ?_⟩
      · exact Prod.ext (show 2 * u.1 - (1 / 2 : ℚ) * (2 * u.1) = u.1 by ring)
          (show (3 / 2 : ℚ) * u.2 - (1 / 3 : ℚ) * ((3 / 2 : ℚ) * u.2) = u.2 by ring)
      · change modularPlaneFiltration.tangentProj (2 * u.1, (3 / 2 : ℚ) * u.2) =
          modularPlaneFiltration.tangentProj x
        rw [← sub_eq_zero, ← map_sub, modularPlaneFiltration.tangentProj_eq_zero_iff]
        have hm : modularPlaneFiltration.fil 0 = modularHodgeLine :=
          DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
        rw [hm, mem_modularHodgeLine_iff]
        change (3 / 2 : ℚ) * u.2 - x.2 = 0
        linarith
    · rintro ⟨z, hz⟩
      have hz1 : z.2 - (1 / 3 : ℚ) * z.2 = u.2 := congrArg (fun p ↦ p.1.2) hz
      have hz2 : modularTangentCoord (modularPlaneFiltration.tangentProj z) =
          modularTangentCoord (modularPlaneFiltration.tangentProj x) :=
        congrArg (fun p ↦ modularTangentCoord p.2) hz
      rw [modularTangentCoord_tangentProj, modularTangentCoord_tangentProj] at hz2
      exact Prod.ext (show x.2 - (3 / 2 : ℚ) * u.2 = 0 by linarith) rfl
  crystalline_le_deRham := by
    rintro _ ⟨_, rfl⟩
    rfl
/-- Split-multiplicative / exceptional-zero weight-$2$ Bloch–Kato complex on $\mathbb{Q}^2$ with
Frobenius $\varphi(x_1, x_2) = (\frac{1}{2} x_1, x_2)$ (unit eigenvalue $\alpha_p = 1$). -/
def splitMultiplicativeComplex : BlochKatoComplex ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  filtration := modularPlaneFiltration
  phi := LinearMap.prodMap ((1 / 2 : ℚ) • LinearMap.id) LinearMap.id
  crisToDeRham := LinearMap.id
  connectingMap :=
    (LinearMap.inl ℚ ℚ ℚ).comp
      ((LinearMap.snd ℚ ℚ ℚ).comp
        (LinearMap.fst ℚ (ℚ × ℚ) ((ℚ × ℚ) ⧸ modularPlaneFiltration.fil 0)))
  deRhamSubspace := ⊤
  exact_connecting := by
    ext ⟨u, q⟩
    obtain ⟨x, rfl⟩ := modularPlaneFiltration.surjective_tangentProj q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      have hu2 : u.2 = 0 := congrArg Prod.fst h0
      refine ⟨(2 * u.1, x.2), Prod.ext ?_ ?_⟩
      · exact Prod.ext (show 2 * u.1 - (1 / 2 : ℚ) * (2 * u.1) = u.1 by ring)
          (show x.2 - x.2 = u.2 by linarith)
      · change modularPlaneFiltration.tangentProj (2 * u.1, x.2) =
          modularPlaneFiltration.tangentProj x
        rw [← sub_eq_zero, ← map_sub, modularPlaneFiltration.tangentProj_eq_zero_iff]
        have hm : modularPlaneFiltration.fil 0 = modularHodgeLine :=
          DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
        rw [hm, mem_modularHodgeLine_iff]
        change x.2 - x.2 = 0
        ring
    · rintro ⟨z, hz⟩
      have hz2 : z.2 - z.2 = u.2 := congrArg (fun p ↦ p.1.2) hz
      exact Prod.ext (show u.2 = 0 by linarith) rfl
  crystalline_le_deRham := fun _ _ ↦ trivial
/-- Distinctness of `modularGoodComplex` and `splitMultiplicativeComplex`. -/
theorem modularGoodComplex_ne_splitMultiplicativeComplex :
    modularGoodComplex ≠ splitMultiplicativeComplex := by
  intro heq
  have hphi : modularGoodComplex.phi (0, 1) = splitMultiplicativeComplex.phi (0, 1) := by rw [heq]
  have hneq : (1 / 3 : ℚ) * 1 = 1 := congrArg Prod.snd hphi
  norm_num at hneq
/-- Identification $H^1_e = \mathbb{Q} \cdot (1, 0)$ for `modularGoodComplex`. -/
theorem blochKatoE_modularGoodComplex : modularGoodComplex.blochKatoE = modularHodgeLine := by
  ext v
  rw [BlochKatoComplex.blochKatoE, LinearMap.mem_range, mem_modularHodgeLine_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ (congrArg Prod.snd hv).symm, fun hv ↦ ?_⟩
  refine ⟨modularPlaneFiltration.tangentProj (0, v.1), Prod.ext ?_ hv.symm⟩
  change modularTangentCoord (modularPlaneFiltration.tangentProj (0, v.1)) - (3 / 2 : ℚ) * 0 = v.1
  rw [modularTangentCoord_tangentProj]
  ring
/-- Identification $H^1_f = \mathbb{Q} \cdot (1, 0)$ for `modularGoodComplex`. -/
theorem blochKatoF_modularGoodComplex : modularGoodComplex.blochKatoF = modularHodgeLine :=
  le_antisymm modularGoodComplex.blochKatoF_le_blochKatoG
    (blochKatoE_modularGoodComplex ▸ modularGoodComplex.blochKatoE_le_blochKatoF)
/-- Classical Kummer–Tate `BlochKatoDuality` pairing $V = \mathbb{Q}_p(0)$ (`tateZeroComplex`)
against $V^*(1) = \mathbb{Q}_p(1)$ (`tateOneComplex`). -/
def tateKummerDuality : BlochKatoDuality ℚ ℚ ℚ (ℚ × ℚ) ℚ ℚ (ℚ × ℚ) where
  prim := tateZeroComplex
  dual := tateOneComplex
  tatePairing := symplecticPlanePairing
  nondegenerate_tate := nondegenerate_symplecticPlanePairing
  deRhamPairing := LinearMap.mul ℚ ℚ
  nondegenerate_deRham := ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩
  orth_filZero := by
    have htop : tateZeroComplex.filtration.fil 0 = ⊤ := DecreasingFiltration.stepAt_fil_self 0 ⊤
    have hbot : tateOneComplex.filtration.fil 0 = ⊥ :=
      DecreasingFiltration.stepAt_fil_of_gt (by omega) ⊤
    rw [htop, hbot]
    ext y
    rw [PadicHodge.mem_pairingOrthRight_iff, Submodule.mem_bot]
    exact ⟨fun h ↦ by simpa using h 1 trivial, fun hy x _ ↦ by simp [hy]⟩
  orth_blochKatoF := by
    have hp : tateZeroComplex.blochKatoF = modularHodgeLine := by
      ext v
      rw [BlochKatoComplex.blochKatoF, LinearMap.mem_range, mem_modularHodgeLine_iff]
      exact ⟨fun ⟨_, hv⟩ ↦ (congrArg Prod.snd hv).symm,
        fun hv ↦ ⟨(v.1, 0), Prod.ext rfl hv.symm⟩⟩
    have hd : tateOneComplex.blochKatoF = modularHodgeLine := by
      ext v
      rw [BlochKatoComplex.blochKatoF, LinearMap.mem_range, mem_modularHodgeLine_iff]
      refine ⟨fun ⟨_, hv⟩ ↦ (congrArg Prod.snd hv).symm, fun hv ↦ ?_⟩
      refine ⟨(0, tateOneFiltration.tangentProj v.1), Prod.ext ?_ hv.symm⟩
      change tateOneTangentCoord (tateOneFiltration.tangentProj v.1) - 2 * 0 = v.1
      rw [tateOneTangentCoord_tangentProj]
      ring
    rw [hp, hd]
    exact orthRight_modularHodgeLine
  blochKatoG_eq_orth_dualE := by
    have hdE : tateOneComplex.blochKatoE = modularHodgeLine := by
      ext v
      rw [BlochKatoComplex.blochKatoE, LinearMap.mem_range, mem_modularHodgeLine_iff]
      refine ⟨fun ⟨_, hv⟩ ↦ (congrArg Prod.snd hv).symm, fun hv ↦ ?_⟩
      refine ⟨tateOneFiltration.tangentProj v.1, Prod.ext ?_ hv.symm⟩
      change tateOneTangentCoord (tateOneFiltration.tangentProj v.1) - 2 * 0 = v.1
      rw [tateOneTangentCoord_tangentProj]
      ring
    rw [hdE, orthLeft_modularHodgeLine]
    rfl
  dualBlochKatoG_eq_orth_primE := by
    have hpE : tateZeroComplex.blochKatoE = ⊥ := by
      ext v
      rw [BlochKatoComplex.blochKatoE, LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, hv.symm⟩⟩
    rw [hpE, PadicHodge.pairingOrthRight_bot]
    rfl
/-- Self-dual good-prime weight-$2$ modular `BlochKatoDuality` on $\mathbb{Q}^2$. -/
def modularSelfDuality : BlochKatoDuality ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  prim := modularGoodComplex
  dual := modularGoodComplex
  tatePairing := symplecticPlanePairing
  nondegenerate_tate := nondegenerate_symplecticPlanePairing
  deRhamPairing := symplecticPlanePairing
  nondegenerate_deRham := nondegenerate_symplecticPlanePairing
  orth_filZero := (DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine).symm ▸
    orthRight_modularHodgeLine
  orth_blochKatoF := blochKatoF_modularGoodComplex.symm ▸ orthRight_modularHodgeLine
  blochKatoG_eq_orth_dualE := by
    rw [blochKatoE_modularGoodComplex, orthLeft_modularHodgeLine]
    rfl
  dualBlochKatoG_eq_orth_primE := by
    rw [blochKatoE_modularGoodComplex, orthRight_modularHodgeLine]
    rfl
/-- Split-multiplicative / exceptional-zero weight-$2$ `BlochKatoDuality` on $\mathbb{Q}^2$ with
unit Frobenius eigenvalue $\alpha_p = 1$ on $D_{\mathrm{cris}}(V_f^*(1))$. -/
def splitMultiplicativeDuality :
    BlochKatoDuality ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  prim := splitMultiplicativeComplex
  dual := splitMultiplicativeComplex
  tatePairing := symplecticPlanePairing
  nondegenerate_tate := nondegenerate_symplecticPlanePairing
  deRhamPairing := symplecticPlanePairing
  nondegenerate_deRham := nondegenerate_symplecticPlanePairing
  orth_filZero := (DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine).symm ▸
    orthRight_modularHodgeLine
  orth_blochKatoF := by
    have hf : splitMultiplicativeComplex.blochKatoF = modularHodgeLine := by
      ext v
      rw [BlochKatoComplex.blochKatoF, LinearMap.mem_range, mem_modularHodgeLine_iff]
      exact ⟨fun ⟨_, hv⟩ ↦ (congrArg Prod.snd hv).symm,
        fun hv ↦ ⟨((0, v.1), 0), Prod.ext rfl hv.symm⟩⟩
    rw [hf]
    exact orthRight_modularHodgeLine
  blochKatoG_eq_orth_dualE := by
    have he : splitMultiplicativeComplex.blochKatoE = ⊥ := by
      ext v
      rw [BlochKatoComplex.blochKatoE, LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, hv.symm⟩⟩
    rw [he, PadicHodge.pairingOrthLeft_bot]
    rfl
  dualBlochKatoG_eq_orth_primE := by
    have he : splitMultiplicativeComplex.blochKatoE = ⊥ := by
      ext v
      rw [BlochKatoComplex.blochKatoE, LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.symm, fun hv ↦ ⟨0, hv.symm⟩⟩
    rw [he, PadicHodge.pairingOrthRight_bot]
    rfl
/-- Distinctness of the good-prime and split-multiplicative modular dualities. -/
theorem modularSelfDuality_ne_splitMultiplicativeDuality :
    modularSelfDuality ≠ splitMultiplicativeDuality :=
  fun heq ↦ modularGoodComplex_ne_splitMultiplicativeComplex (congrArg BlochKatoDuality.prim heq)
/-- Vanishing of $D_{\mathrm{cris}}^{\varphi = 1}$ for the Kummer dual in `tateKummerDuality`. -/
theorem phiFixedSubspace_tateKummerDuality_dual :
    phiFixedSubspace tateKummerDuality.dual.phi = ⊥ := by
  ext x
  rw [mem_phiFixedSubspace_iff, Submodule.mem_bot]
  change (1 / 2 : ℚ) * x = x ↔ x = 0
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by rw [hx, mul_zero]⟩
/-- Bijectivity of Fontaine's dual exponential for `tateKummerDuality` ($V = \mathbb{Q}_p(0)$). -/
theorem bijective_dualExp_tateKummerDuality : Function.Bijective tateKummerDuality.dualExp :=
  tateKummerDuality.bijective_dualExp_of_dual_phiFixed_eq_bot
    phiFixedSubspace_tateKummerDuality_dual
/-- Vanishing of $D_{\mathrm{cris}}^{\varphi = 1}$ for `modularGoodComplex`. -/
theorem phiFixedSubspace_modularGoodComplex : phiFixedSubspace modularGoodComplex.phi = ⊥ := by
  ext v
  rw [mem_phiFixedSubspace_iff, Submodule.mem_bot]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ map_zero modularGoodComplex.phi⟩
  have h1 : (1 / 2 : ℚ) * v.1 = v.1 := congrArg Prod.fst hv
  have h2 : (1 / 3 : ℚ) * v.2 = v.2 := congrArg Prod.snd hv
  exact Prod.ext (show v.1 = 0 by linarith) (show v.2 = 0 by linarith)
/-- Bijectivity of Fontaine's dual exponential for `modularSelfDuality`. -/
theorem bijective_dualExp_modularSelfDuality : Function.Bijective modularSelfDuality.dualExp :=
  modularSelfDuality.bijective_dualExp_of_dual_phiFixed_eq_bot phiFixedSubspace_modularGoodComplex
/-- Explicit evaluation of `modularSelfDuality.dualExp` on $\pi_s(0, 1)$, yielding $(-1, 0)$. -/
theorem dualExp_modularSelfDuality_singular_gen :
    (modularSelfDuality.dualExp (modularSelfDuality.prim.singularProj (0, 1))).1 = (-1, 0) := by
  have hm : modularSelfDuality.prim.filtration.fil 0 = modularHodgeLine :=
    DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
  have hmem : (-1, (0 : ℚ)) ∈ modularSelfDuality.prim.filtration.fil 0 := by
    rw [hm, mem_modularHodgeLine_iff]
  suffices hsub :
      modularSelfDuality.dualExp (modularSelfDuality.prim.singularProj (0, 1)) = ⟨(-1, 0), hmem⟩ by
    exact congrArg Subtype.val hsub
  apply modularSelfDuality.cotangentDualTangentEquiv.injective
  apply LinearMap.ext
  intro q
  obtain ⟨y, rfl⟩ := modularSelfDuality.dual.filtration.surjective_tangentProj q
  change modularSelfDuality.deRhamPairing
      (modularSelfDuality.dualExp (modularSelfDuality.prim.singularProj (0, 1))).1 y =
    modularSelfDuality.deRhamPairing (-1, 0) y
  rw [modularSelfDuality.deRhamPairing_dualExp_singularProj]
  change symplecticPlanePairing (0, 1)
      (modularTangentCoord (modularPlaneFiltration.tangentProj y) - (3 / 2 : ℚ) * 0, 0) =
    symplecticPlanePairing (-1, 0) y
  rw [modularTangentCoord_tangentProj]
  dsimp [symplecticPlanePairing]
  ring
/-- One-dimensionality of $\mathrm{Fil}^0 D_{\mathrm{dR}}(V_f)$ in `modularSelfDuality`. -/
theorem finrank_filZero_modularSelfDuality :
    Module.finrank ℚ (modularSelfDuality.prim.filtration.fil 0) = 1 := by
  have hm : modularSelfDuality.prim.filtration.fil 0 = modularHodgeLine :=
    DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
  rw [hm]
  have hne : ((1 : ℚ), (0 : ℚ)) ≠ 0 := fun h0 ↦ by norm_num at h0
  refine (finrank_eq_one_iff_of_ne_zero' ⟨(1, 0), rfl⟩ (Subtype.coe_ne_coe.mp hne)).mpr ?_
  rintro ⟨⟨x, y⟩, hxy⟩
  have hy : y = 0 := hxy
  exact ⟨x, Subtype.ext (Prod.ext (show x * 1 = x by ring) (show x * 0 = y by linarith))⟩
/-- **Exceptional-Zero Sharpness Theorem**: in `splitMultiplicativeDuality` ($\alpha_p = 1$, so
$D_{\mathrm{cris}}(V_f^*(1))^{\varphi = 1} \ne \bot$), $\mathrm{Fil}^0 D_{\mathrm{dR}}(V_f)$ is
nontrivial and $\pi_s(0, 1) \ne 0$ in $H^1_s(V_f)$, yet $\exp^*(\pi_s(0, 1)) = 0$, so $\exp^*$ is
not injective. -/
theorem splitMultiplicative_singular_ne_zero_and_dualExp_eq_zero :
    Nontrivial (splitMultiplicativeDuality.prim.filtration.fil 0) ∧
      splitMultiplicativeDuality.prim.singularProj (0, 1) ≠ 0 ∧
      splitMultiplicativeDuality.dualExp
        (splitMultiplicativeDuality.prim.singularProj (0, 1)) = 0 ∧
      ¬ Function.Injective splitMultiplicativeDuality.dualExp := by
  have hm : splitMultiplicativeDuality.prim.filtration.fil 0 = modularHodgeLine :=
    DecreasingFiltration.stepAt_fil_self 0 modularHodgeLine
  have hmem1 : ((1 : ℚ), (0 : ℚ)) ∈ splitMultiplicativeDuality.prim.filtration.fil 0 := by
    rw [hm, mem_modularHodgeLine_iff]
  have hnontriv : Nontrivial (splitMultiplicativeDuality.prim.filtration.fil 0) :=
    ⟨⟨(1, 0), hmem1⟩, 0, fun h0 ↦ by
      have h1 : (1 : ℚ) = 0 := congrArg (fun u ↦ u.1.1) h0
      norm_num at h1⟩
  have hsing : splitMultiplicativeDuality.prim.singularProj (0, 1) ≠ 0 := by
    rw [splitMultiplicativeDuality.prim.singularProj_ne_zero_iff_notMem_blochKatoF]
    rintro ⟨p, hp⟩
    have h2 : (0 : ℚ) = 1 := congrArg Prod.snd hp
    norm_num at h2
  have hexp0 : splitMultiplicativeDuality.dualExp
        (splitMultiplicativeDuality.prim.singularProj (0, 1)) = 0 := by
    apply splitMultiplicativeDuality.cotangentDualTangentEquiv.injective
    rw [map_zero]
    apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := splitMultiplicativeDuality.dual.filtration.surjective_tangentProj q
    change splitMultiplicativeDuality.deRhamPairing
      (splitMultiplicativeDuality.dualExp
        (splitMultiplicativeDuality.prim.singularProj (0, 1))).1 y = 0
    rw [splitMultiplicativeDuality.deRhamPairing_dualExp_singularProj]
    change (0 : ℚ) * 0 - 1 * 0 = 0
    ring
  exact ⟨hnontriv, hsing, hexp0, fun hinj ↦ hsing (hinj (by rw [hexp0, map_zero]))⟩

end ClassicalArchetypes

end PadicHodge.FontaineDualExponential
