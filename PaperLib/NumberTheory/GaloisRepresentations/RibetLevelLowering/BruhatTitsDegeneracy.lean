module

public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.RegularShimuraGraph
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Iwahori $U_p$ Calculus, Steinberg Cocycles, and Ribet Level-Raising Sign Matching

This module develops the Iwahori Hecke operator $U_q$, the Atkin–Lehner edge involution $w_q$,
Steinberg harmonic cocycles, the Eichler–Shimura quadratic polynomial on oldforms, Ribet's
level-raising sign-matching theorem, and the bipartite versus non-bipartite degeneracy kernel
dichotomy on finite $(q + 1)$-regular Shimura quotient graphs (K. A. Ribet, *Invent. Math.* **100**
(1990), 431–476, §§3–5; F. Diamond and R. Taylor, *Invent. Math.* **115** (1994), 435–462, §2),
following:
* the Atkin–Lehner involution `atkinLehnerWq` ($w_q$), the non-backtracking Iwahori Hecke operator
  `iwahoriUq` ($U_q$), the fundamental identity $(U_q \varphi)(e) = (\alpha^* \varphi)_1(t(e)) -
  \varphi(\bar{e})$, and Ribet's Atkin–Lehner twisted self-adjointness
  $\langle U_q \varphi_1, w_q \varphi_2 \rangle_E = \langle \varphi_1, w_q (U_q \varphi_2)
  \rangle_E$ (equivalently $U_q^* = w_q \circ U_q \circ w_q$);
* oldspace orthogonality of `ker (dualDegeneracy G)` and the exact action $U_q = -w_q$ and
  $U_q^2 = \mathrm{id}$ on all of `ker (dualDegeneracy G)`, specializing to $U_q = +1$ on the
  Steinberg harmonic cocycle submodule `steinbergHarmonicSubmodule` and $U_q = -1$ on
  `symmetricHarmonicSubmodule`, together with their direct-sum decomposition when $2 \in R^\times$;
* the exact $U_q$ action $U_q(\alpha(f, g)) = \alpha(-g, q f + T_q g)$ on oldforms, the universal
  and eigenform Eichler–Shimura quadratic relations $(U_q^2 - a U_q + q\,\mathrm{id})\alpha(f, g) =
  0$, and Ribet's level-raising sign-matching theorem producing both the newform-congruent
  $\pm 1$-eigenlines $\psi_+ = \alpha(f, -f)$, $\psi_- = \alpha(f, f)$ in $\ker(\alpha^*)$ and the
  unramified companion $\pm q$-eigenlines $\eta_+ = \alpha(f, -q f)$, $\eta_- = \alpha(f, q f)$;
* explicit $q = 2, 3$ Steinberg and $w_2$-symmetric harmonic cocycle bases on `thetaShimuraGraph`,
  and the complete classification of `ker twoDegeneracy` on non-bipartite `tetrahedralShimuraGraph`
  ($\simeq R$) versus bipartite `thetaShimuraGraph` ($\simeq R \times R$), with sharpness witnesses
  over $\mathbb{Q}$ and $\mathbb{Z}/5\mathbb{Z}$.

## Main declarations

- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.atkinLehnerWq`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.iwahoriUq`: Atkin–Lehner involution
  $w_q$ and non-backtracking Iwahori operator $U_q$
- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.steinbergHarmonicSubmodule`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.symmetricHarmonicSubmodule`: Steinberg
  and $w_q$-symmetric harmonic cocycle submodules inside $\ker(\alpha^*)$
- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.iwahoriUq_eq_self_of_mem_steinberg`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.iwahoriUq_sq_eq_self_of_mem_ker`:
  Steinberg eigenvalue $U_q = +1$ and quadratic relation $U_q^2 = 1$ on $\ker(\alpha^*)$
- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.iwahoriUq_twoDegeneracy`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.eichlerShimura_quadratic_on_eigenpair`:
  oldform $U_q$ matrix action and Eichler–Shimura quadratic polynomial
- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.levelRaising_plus_iwahoriUq_eq_self`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.levelRaising_minus_iwahoriUq_eq_neg`:
  Ribet's level-raising sign-matching theorem for $T_q f = \pm(q + 1) f$
- `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.kerTwoDegeneracyTetrahedralEquiv`,
  `NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy.kerTwoDegeneracyThetaEquiv`,
  `BruhatTitsDegeneracy.bipartite_vs_nonbipartite_kernel_sharpness_rat`:
  bipartite vs. non-bipartite degeneracy kernel classification and sharpness

- Companion TeX (`\label{subsec:rll-bruhat-tits-degeneracy}`): module overview
- Definition (`\label{def:rll-iwahori-atkin-lehner-steinberg}`): `atkinLehnerWq`, `iwahoriUq`,
  `steinbergHarmonicSubmodule`, `symmetricHarmonicSubmodule`
- Lemma (`\label{lem:rll-iwahori-fundamental-identity}`): `atkinLehnerWq_apply`,
  `atkinLehnerWq_involutive`, `atkinLehnerWq_comp_self`, `atkinLehnerWq_sq`,
  `edgePairing_atkinLehnerWq`, `edgePairing_atkinLehnerWq_self`, `atkinLehnerWq_twoDegeneracy`,
  `dualDegeneracy_atkinLehnerWq`, `opp_mem_outEdges_tgt`, `iwahoriUq_apply`,
  `iwahoriUq_apply_eq_dualDegeneracy_sub`, `iwahoriUq_add_atkinLehnerWq`,
  `edgePairing_iwahoriUq_atkinLehnerWq`, `edgePairing_iwahoriUq_adjoint`
- Theorem (`\label{thm:rll-steinberg-orthogonality-and-eigenvalues}`):
  `mem_steinbergHarmonicSubmodule_iff`, `mem_symmetricHarmonicSubmodule_iff`,
  `mem_ker_dualDegeneracy_iff_edgePairing_twoDegeneracy`,
  `steinbergHarmonicSubmodule_le_ker_dualDegeneracy`,
  `symmetricHarmonicSubmodule_le_ker_dualDegeneracy`, `iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker`,
  `iwahoriUq_sq_eq_self_of_mem_ker`, `sub_atkinLehnerWq_mem_steinberg_of_mem_ker`,
  `add_atkinLehnerWq_mem_symmetric_of_mem_ker`, `atkinLehnerWq_eq_neg_of_mem_steinberg`,
  `iwahoriUq_eq_self_of_mem_steinberg`, `atkinLehnerWq_eq_self_of_mem_symmetric`,
  `iwahoriUq_eq_neg_of_mem_symmetric`, `steinberg_inf_symmetric_eq_bot`,
  `steinberg_sup_symmetric_eq_ker_dualDegeneracy`
- Theorem (`\label{thm:rll-iwahori-oldspace-quadratic}`): `iwahoriUq_twoDegeneracy`,
  `iwahoriUq_twoDegeneracy_fst`, `iwahoriUq_twoDegeneracy_snd`,
  `iwahoriUq_sq_twoDegeneracy_sub_hecke_lift`, `eichlerShimura_quadratic_on_eigenpair`,
  `eichlerShimura_quadratic_on_eigenform_span`
- Theorem (`\label{thm:rll-level-raising-sign-matching}`): `levelRaising_plus_mem_steinberg`,
  `levelRaising_plus_dualDegeneracy_eq_zero`, `levelRaising_plus_iwahoriUq_eq_self`,
  `levelRaising_plus_companion_eigenvalue`, `levelRaising_minus_mem_symmetric`,
  `levelRaising_minus_dualDegeneracy_eq_zero`, `levelRaising_minus_iwahoriUq_eq_neg`,
  `levelRaising_minus_companion_eigenvalue`
- Definition (`\label{def:rll-concrete-cocycles-and-kernel-pairs}`): `thetaCocycle01`,
  `thetaCocycle02`, `thetaSymHarmonic01`, `thetaSymHarmonic02`, `eisensteinKernelPair`,
  `thetaSignFn`, `thetaSignFn_false`, `thetaSignFn_true`, `bipartiteSignKernelPair`
- Proposition (`\label{prop:rll-small-parameter-checks}`): `thetaCocycle01_mem_steinberg`,
  `thetaCocycle02_mem_steinberg`, `linearIndependent_thetaCocycles`,
  `thetaSymHarmonic01_mem_symmetric`, `thetaSymHarmonic02_mem_symmetric`,
  `linearIndependent_thetaSymHarmonics`, `vertexHecke_thetaSignFn`,
  `thetaSign_levelRaising_q_two`, `thetaSign_levelRaising_q_three`
- Theorem (`\label{thm:rll-bipartite-kernel-sharpness}`): `mem_ker_twoDegeneracy_tetrahedral_iff`,
  `ker_twoDegeneracy_tetrahedral_eq_span`, `kerTwoDegeneracyTetrahedralEquiv`,
  `tetrahedral_symmetric_kernel_eq_zero`, `mem_ker_twoDegeneracy_theta_iff`,
  `kerTwoDegeneracyThetaEquiv`, `linearIndependent_theta_kernel_basis`,
  `ker_twoDegeneracy_theta_eq_span`, `bipartite_vs_nonbipartite_kernel_sharpness_rat`,
  `bipartite_vs_nonbipartite_kernel_sharpness_zmod5`
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy

open NumberTheory.GaloisRepresentations
open NumberTheory.GaloisRepresentations.RegularShimuraGraph
open scoped BigOperators Matrix

/-! ### Section 1: Atkin–Lehner Involution $w_q$, Iwahori $U_q$, and Steinberg Cocycles -/

section IwahoriAndSteinberg

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}
variable {R : Type*} [CommRing R]

/-- The $R$-linear Atkin–Lehner edge-reversal involution $(w_q \varphi)(e) = \varphi(\bar{e})$. -/
def atkinLehnerWq (G : RegularShimuraGraph V E q) : (E → R) →ₗ[R] (E → R) where
  toFun φ e := φ (G.opp e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `atkinLehnerWq`. -/
theorem atkinLehnerWq_apply (G : RegularShimuraGraph V E q) (φ : E → R) (e : E) :
    atkinLehnerWq G φ e = φ (G.opp e) :=
  rfl

/-- `atkinLehnerWq` is an involution on `E → R`. -/
theorem atkinLehnerWq_involutive (G : RegularShimuraGraph V E q) (φ : E → R) :
    atkinLehnerWq G (atkinLehnerWq G φ) = φ := by
  ext e
  simp [atkinLehnerWq_apply]

/-- Operator-level involution identity $w_q \circ w_q = \mathrm{id}$. -/
theorem atkinLehnerWq_comp_self (G : RegularShimuraGraph V E q) :
    (atkinLehnerWq (R := R) G).comp (atkinLehnerWq G) = LinearMap.id := by
  ext φ e
  simp [atkinLehnerWq_apply]

/-- Squared endomorphism identity `(atkinLehnerWq G ^ 2) = 1`. -/
theorem atkinLehnerWq_sq (G : RegularShimuraGraph V E q) :
    (atkinLehnerWq (R := R) G) ^ 2 = LinearMap.id :=
  atkinLehnerWq_comp_self G

/-- `atkinLehnerWq` is self-adjoint with respect to `edgePairing`. -/
theorem edgePairing_atkinLehnerWq (G : RegularShimuraGraph V E q) (φ₁ φ₂ : E → R) :
    edgePairing (atkinLehnerWq G φ₁) φ₂ = edgePairing φ₁ (atkinLehnerWq G φ₂) :=
  edgePairing_opp G φ₁ φ₂

/-- `atkinLehnerWq` preserves `edgePairing` isometrically:
$\langle w_q \varphi_1, w_q \varphi_2 \rangle_E = \langle \varphi_1, \varphi_2 \rangle_E$. -/
theorem edgePairing_atkinLehnerWq_self (G : RegularShimuraGraph V E q) (φ₁ φ₂ : E → R) :
    edgePairing (atkinLehnerWq G φ₁) (atkinLehnerWq G φ₂) = edgePairing φ₁ φ₂ := by
  rw [edgePairing_atkinLehnerWq, atkinLehnerWq_involutive]

/-- `atkinLehnerWq` swaps the two components of `twoDegeneracy`:
$w_q(\alpha(f, g)) = \alpha(g, f)$. -/
theorem atkinLehnerWq_twoDegeneracy (G : RegularShimuraGraph V E q) (f g : V → R) :
    atkinLehnerWq G (twoDegeneracy G (f, g)) = twoDegeneracy G (g, f) := by
  ext e
  simp only [atkinLehnerWq_apply, twoDegeneracy_apply, G.src_opp, G.tgt_opp]
  exact add_comm (f (G.tgt e)) (g (G.src e))

/-- `dualDegeneracy` intertwines `atkinLehnerWq` with `Prod.swap`. -/
theorem dualDegeneracy_atkinLehnerWq (G : RegularShimuraGraph V E q) (φ : E → R) :
    dualDegeneracy G (atkinLehnerWq G φ) = Prod.swap (dualDegeneracy G φ) := by
  ext v
  · rw [dualDegeneracy_fst_apply, Prod.fst_swap, dualDegeneracy_snd_apply,
      G.sum_inEdges_eq_sum_outEdges_opp]
    rfl
  · rw [dualDegeneracy_snd_apply, Prod.snd_swap, dualDegeneracy_fst_apply,
      G.sum_outEdges_eq_sum_inEdges_opp]
    rfl

/-- The reversed edge `G.opp e` belongs to the outgoing star `G.outEdges (G.tgt e)`. -/
theorem opp_mem_outEdges_tgt (G : RegularShimuraGraph V E q) (e : E) :
    G.opp e ∈ G.outEdges (G.tgt e) := by
  rw [G.mem_outEdges, G.src_opp]

/-- The $R$-linear non-backtracking Iwahori Hecke operator $U_q : R^E \to R^E$. -/
def iwahoriUq (G : RegularShimuraGraph V E q) : (E → R) →ₗ[R] (E → R) where
  toFun φ e := ∑ e' ∈ (G.outEdges (G.tgt e)).erase (G.opp e), φ e'
  map_add' φ₁ φ₂ := by
    ext e
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    ext e
    simp [Finset.mul_sum]

/-- Pointwise formula for `iwahoriUq`. -/
theorem iwahoriUq_apply (G : RegularShimuraGraph V E q) (φ : E → R) (e : E) :
    iwahoriUq G φ e = ∑ e' ∈ (G.outEdges (G.tgt e)).erase (G.opp e), φ e' :=
  rfl

/-- **Fundamental Identity for $U_q$**: $(U_q \varphi)(e) = (\alpha^* \varphi)_1(t(e)) -
\varphi(\bar{e})$. -/
theorem iwahoriUq_apply_eq_dualDegeneracy_sub
    (G : RegularShimuraGraph V E q) (φ : E → R) (e : E) :
    iwahoriUq G φ e = (dualDegeneracy G φ).1 (G.tgt e) - φ (G.opp e) := by
  have hadd := Finset.add_sum_erase (G.outEdges (G.tgt e)) φ (opp_mem_outEdges_tgt G e)
  rw [iwahoriUq_apply, dualDegeneracy_fst_apply, ← hadd]
  ring

/-- Operator form of the fundamental identity:
$(U_q + w_q)(\varphi) = \alpha(0, (\alpha^* \varphi)_1)$. -/
theorem iwahoriUq_add_atkinLehnerWq (G : RegularShimuraGraph V E q) (φ : E → R) :
    (iwahoriUq (R := R) G + atkinLehnerWq (R := R) G) φ =
      twoDegeneracy G (0, (dualDegeneracy G φ).1) := by
  ext e
  rw [LinearMap.add_apply, Pi.add_apply, iwahoriUq_apply_eq_dualDegeneracy_sub,
    atkinLehnerWq_apply, twoDegeneracy_apply]
  dsimp only
  rw [Pi.zero_apply, zero_add]
  ring

/-- **Ribet–Atkin–Lehner Twisted Symmetry of $U_q$**: $U_q$ is symmetric with respect to the
twisted pairing $\langle \varphi_1, w_q \varphi_2 \rangle_E$. -/
theorem edgePairing_iwahoriUq_atkinLehnerWq
    (G : RegularShimuraGraph V E q) (φ₁ φ₂ : E → R) :
    edgePairing (iwahoriUq G φ₁) (atkinLehnerWq G φ₂) =
      edgePairing φ₁ (atkinLehnerWq G (iwahoriUq G φ₂)) := by
  have hexp : ∀ ψ₁ ψ₂ : E → R,
      edgePairing (iwahoriUq G ψ₁) (atkinLehnerWq G ψ₂) =
        vertexPairing (dualDegeneracy G ψ₁).1 (dualDegeneracy G ψ₂).1 - edgePairing ψ₁ ψ₂ := by
    intro ψ₁ ψ₂
    have hu : iwahoriUq G ψ₁ =
        twoDegeneracy G (0, (dualDegeneracy G ψ₁).1) - atkinLehnerWq G ψ₁ := by
      ext e
      rw [Pi.sub_apply, twoDegeneracy_apply, atkinLehnerWq_apply,
        iwahoriUq_apply_eq_dualDegeneracy_sub]
      dsimp only
      rw [Pi.zero_apply, zero_add]
    rw [hu, edgePairing_sub_left, twoDegeneracy_dualDegeneracy_adjoint,
      dualDegeneracy_atkinLehnerWq, prodVertexPairing_zero_fst, Prod.snd_swap,
      edgePairing_atkinLehnerWq_self]
  calc
    edgePairing (iwahoriUq G φ₁) (atkinLehnerWq G φ₂) =
        vertexPairing (dualDegeneracy G φ₁).1 (dualDegeneracy G φ₂).1 - edgePairing φ₁ φ₂ :=
      hexp φ₁ φ₂
    _ = vertexPairing (dualDegeneracy G φ₂).1 (dualDegeneracy G φ₁).1 - edgePairing φ₂ φ₁ := by
      rw [vertexPairing_comm, edgePairing_comm φ₁ φ₂]
    _ = edgePairing (iwahoriUq G φ₂) (atkinLehnerWq G φ₁) := (hexp φ₂ φ₁).symm
    _ = edgePairing (atkinLehnerWq G φ₁) (iwahoriUq G φ₂) := edgePairing_comm _ _
    _ = edgePairing φ₁ (atkinLehnerWq G (iwahoriUq G φ₂)) :=
      edgePairing_atkinLehnerWq G φ₁ (iwahoriUq G φ₂)

/-- Formal adjoint of $U_q$ under the untwisted pairing `edgePairing`:
$U_q^* = w_q \circ U_q \circ w_q$. -/
theorem edgePairing_iwahoriUq_adjoint
    (G : RegularShimuraGraph V E q) (φ₁ φ₂ : E → R) :
    edgePairing (iwahoriUq G φ₁) φ₂ =
      edgePairing φ₁ (atkinLehnerWq G (iwahoriUq G (atkinLehnerWq G φ₂))) := by
  have h := edgePairing_iwahoriUq_atkinLehnerWq G φ₁ (atkinLehnerWq G φ₂)
  rwa [atkinLehnerWq_involutive] at h

end IwahoriAndSteinberg

section HarmonicSubmoduleDefs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}

/-- The **Steinberg harmonic cocycle submodule** $\mathcal{H}_{\mathrm{St}}(G, R) \subseteq R^E$ of
orientation-antisymmetric edge cochains with vanishing outgoing sum at every vertex. -/
def steinbergHarmonicSubmodule (G : RegularShimuraGraph V E q) (R : Type*) [CommRing R] :
    Submodule R (E → R) where
  carrier := { φ : E → R | (∀ e : E, φ (G.opp e) = -φ e) ∧ ∀ v : V, ∑ e ∈ G.outEdges v, φ e = 0 }
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · simp only [Pi.add_apply, h₁.1 e, h₂.1 e]
      ring
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h₁.2 v, h₂.2 v, add_zero]
  zero_mem' := by simp
  smul_mem' c {φ} h := by
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h.1 e]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.2 v, mul_zero]

/-- The **$w_q$-symmetric harmonic submodule** $\mathcal{H}_+(G, R) \subseteq R^E$ of
orientation-invariant edge cochains with vanishing outgoing sum at every vertex. -/
def symmetricHarmonicSubmodule (G : RegularShimuraGraph V E q) (R : Type*) [CommRing R] :
    Submodule R (E → R) where
  carrier := { φ : E → R | (∀ e : E, φ (G.opp e) = φ e) ∧ ∀ v : V, ∑ e ∈ G.outEdges v, φ e = 0 }
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · simp only [Pi.add_apply, h₁.1 e, h₂.1 e]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h₁.2 v, h₂.2 v, add_zero]
  zero_mem' := by simp
  smul_mem' c {φ} h := by
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h.1 e]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.2 v, mul_zero]

end HarmonicSubmoduleDefs

section HarmonicSubmoduleTheorems

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}
variable {R : Type*} [CommRing R]

/-- Membership characterization for `steinbergHarmonicSubmodule`. -/
theorem mem_steinbergHarmonicSubmodule_iff (G : RegularShimuraGraph V E q) (φ : E → R) :
    φ ∈ steinbergHarmonicSubmodule G R ↔
      (∀ e : E, φ (G.opp e) = -φ e) ∧ ∀ v : V, ∑ e ∈ G.outEdges v, φ e = 0 :=
  Iff.rfl

/-- Membership characterization for `symmetricHarmonicSubmodule`. -/
theorem mem_symmetricHarmonicSubmodule_iff (G : RegularShimuraGraph V E q) (φ : E → R) :
    φ ∈ symmetricHarmonicSubmodule G R ↔
      (∀ e : E, φ (G.opp e) = φ e) ∧ ∀ v : V, ∑ e ∈ G.outEdges v, φ e = 0 :=
  Iff.rfl

/-- **Orthogonality to Oldspace**: `φ ∈ ker (dualDegeneracy G)` iff `φ` is orthogonal under
`edgePairing` to `twoDegeneracy G x` for all `x`. -/
theorem mem_ker_dualDegeneracy_iff_edgePairing_twoDegeneracy
    (G : RegularShimuraGraph V E q) (φ : E → R) :
    φ ∈ LinearMap.ker (dualDegeneracy G) ↔
      ∀ x : (V → R) × (V → R), edgePairing (twoDegeneracy G x) φ = 0 := by
  constructor
  · intro hker x
    rw [twoDegeneracy_dualDegeneracy_adjoint, LinearMap.mem_ker.1 hker,
      prodVertexPairing_zero_right]
  · intro horth
    rw [LinearMap.mem_ker]
    ext v
    · have h := horth (Pi.single v 1, 0)
      rwa [twoDegeneracy_dualDegeneracy_adjoint, prodVertexPairing_single_fst] at h
    · have h := horth (0, Pi.single v 1)
      rwa [twoDegeneracy_dualDegeneracy_adjoint, prodVertexPairing_single_snd] at h

/-- Every Steinberg harmonic cocycle lies in `ker (dualDegeneracy G)`. -/
theorem steinbergHarmonicSubmodule_le_ker_dualDegeneracy (G : RegularShimuraGraph V E q) :
    steinbergHarmonicSubmodule G R ≤ LinearMap.ker (dualDegeneracy G) := by
  intro φ hφ
  rw [LinearMap.mem_ker]
  ext v
  · exact hφ.2 v
  · rw [dualDegeneracy_snd_apply, G.sum_inEdges_eq_sum_outEdges_opp]
    have hneg : (∑ e ∈ G.outEdges v, φ (G.opp e)) = -∑ e ∈ G.outEdges v, φ e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ ↦ hφ.1 e)
    rw [hneg, hφ.2 v, neg_zero]
    rfl

/-- Every $w_q$-symmetric harmonic cochain lies in `ker (dualDegeneracy G)`. -/
theorem symmetricHarmonicSubmodule_le_ker_dualDegeneracy (G : RegularShimuraGraph V E q) :
    symmetricHarmonicSubmodule G R ≤ LinearMap.ker (dualDegeneracy G) := by
  intro φ hφ
  rw [LinearMap.mem_ker]
  ext v
  · exact hφ.2 v
  · rw [dualDegeneracy_snd_apply, G.sum_inEdges_eq_sum_outEdges_opp]
    rw [Finset.sum_congr rfl (fun e _ ↦ hφ.1 e), hφ.2 v]
    rfl

/-- On `ker (dualDegeneracy G)`, the Iwahori operator $U_q$ coincides with $-w_q$. -/
theorem iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ LinearMap.ker (dualDegeneracy G)) :
    iwahoriUq G φ = -atkinLehnerWq G φ := by
  have h1 : (dualDegeneracy G φ).1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hφ)
  ext e
  rw [iwahoriUq_apply_eq_dualDegeneracy_sub, h1]
  simp [atkinLehnerWq_apply]

/-- Unconditional quadratic relation $U_q^2 \varphi = \varphi$ on `ker (dualDegeneracy G)`. -/
theorem iwahoriUq_sq_eq_self_of_mem_ker
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ LinearMap.ker (dualDegeneracy G)) :
    (iwahoriUq (R := R) G ^ 2) φ = φ := by
  have hwker : atkinLehnerWq G φ ∈ LinearMap.ker (dualDegeneracy G) := by
    rw [LinearMap.mem_ker, dualDegeneracy_atkinLehnerWq, LinearMap.mem_ker.1 hφ]
    rfl
  have hnegker : -atkinLehnerWq G φ ∈ LinearMap.ker (dualDegeneracy G) :=
    Submodule.neg_mem _ hwker
  rw [pow_two, mul_apply_eq_comp, iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker G hφ,
    iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker G hnegker, map_neg, neg_neg,
    atkinLehnerWq_involutive]

/-- Anti-symmetrizing any $\varphi \in \ker(\alpha^*)$ by $\varphi - w_q \varphi$ lands in
`steinbergHarmonicSubmodule G R`. -/
theorem sub_atkinLehnerWq_mem_steinberg_of_mem_ker
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ LinearMap.ker (dualDegeneracy G)) :
    φ - atkinLehnerWq G φ ∈ steinbergHarmonicSubmodule G R := by
  have hwker : atkinLehnerWq G φ ∈ LinearMap.ker (dualDegeneracy G) := by
    rw [LinearMap.mem_ker, dualDegeneracy_atkinLehnerWq, LinearMap.mem_ker.1 hφ]
    rfl
  have hsub := Submodule.sub_mem _ hφ hwker
  refine ⟨fun e ↦ ?_, fun v ↦ congrFun (congrArg Prod.fst (LinearMap.mem_ker.1 hsub)) v⟩
  simp only [Pi.sub_apply, atkinLehnerWq_apply, G.opp_opp]
  ring

/-- Symmetrizing any $\varphi \in \ker(\alpha^*)$ by $\varphi + w_q \varphi$ lands in
`symmetricHarmonicSubmodule G R`. -/
theorem add_atkinLehnerWq_mem_symmetric_of_mem_ker
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ LinearMap.ker (dualDegeneracy G)) :
    φ + atkinLehnerWq G φ ∈ symmetricHarmonicSubmodule G R := by
  have hwker : atkinLehnerWq G φ ∈ LinearMap.ker (dualDegeneracy G) := by
    rw [LinearMap.mem_ker, dualDegeneracy_atkinLehnerWq, LinearMap.mem_ker.1 hφ]
    rfl
  have hadd := Submodule.add_mem _ hφ hwker
  refine ⟨fun e ↦ ?_, fun v ↦ congrFun (congrArg Prod.fst (LinearMap.mem_ker.1 hadd)) v⟩
  simp only [Pi.add_apply, atkinLehnerWq_apply, G.opp_opp, add_comm]

/-- On `steinbergHarmonicSubmodule G R`, the Atkin–Lehner involution acts by $-1$. -/
theorem atkinLehnerWq_eq_neg_of_mem_steinberg
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ steinbergHarmonicSubmodule G R) :
    atkinLehnerWq G φ = -φ :=
  funext hφ.1

/-- **Steinberg $U_q = +1$ Eigenvalue Theorem**: every Steinberg harmonic cocycle satisfies
`iwahoriUq G φ = φ`. -/
theorem iwahoriUq_eq_self_of_mem_steinberg
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ steinbergHarmonicSubmodule G R) :
    iwahoriUq G φ = φ := by
  rw [iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker G
    (steinbergHarmonicSubmodule_le_ker_dualDegeneracy G hφ),
    atkinLehnerWq_eq_neg_of_mem_steinberg G hφ, neg_neg]

/-- On `symmetricHarmonicSubmodule G R`, the Atkin–Lehner involution acts by $+1$. -/
theorem atkinLehnerWq_eq_self_of_mem_symmetric
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ symmetricHarmonicSubmodule G R) :
    atkinLehnerWq G φ = φ :=
  funext hφ.1

/-- On `symmetricHarmonicSubmodule G R`, the Iwahori operator $U_q$ acts by $-1$. -/
theorem iwahoriUq_eq_neg_of_mem_symmetric
    (G : RegularShimuraGraph V E q) {φ : E → R}
    (hφ : φ ∈ symmetricHarmonicSubmodule G R) :
    iwahoriUq G φ = -φ := by
  rw [iwahoriUq_eq_neg_atkinLehnerWq_of_mem_ker G
    (symmetricHarmonicSubmodule_le_ker_dualDegeneracy G hφ),
    atkinLehnerWq_eq_self_of_mem_symmetric G hφ]

/-- Whenever $2 \in R^\times$, `steinbergHarmonicSubmodule` and `symmetricHarmonicSubmodule`
intersect trivially. -/
theorem steinberg_inf_symmetric_eq_bot
    (G : RegularShimuraGraph V E q) (h2 : IsUnit (2 : R)) :
    steinbergHarmonicSubmodule G R ⊓ symmetricHarmonicSubmodule G R = ⊥ := by
  rcases h2 with ⟨u, hu⟩
  rw [Submodule.eq_bot_iff]
  rintro φ ⟨hSt, hSym⟩
  ext e
  have h2φ : (2 : R) * φ e = 0 := by
    have hφneg : φ e = -φ e := (hSym.1 e).symm.trans (hSt.1 e)
    calc
      (2 : R) * φ e = φ e + φ e := two_mul (φ e)
      _ = φ e + (-φ e) := congrArg (φ e + ·) hφneg
      _ = 0 := add_neg_cancel (φ e)
  calc
    φ e = (↑u⁻¹ * ↑u) * φ e := by simp
    _ = ↑u⁻¹ * ((2 : R) * φ e) := by rw [hu, mul_assoc]
    _ = 0 := by rw [h2φ, mul_zero]

/-- Whenever $2 \in R^\times$, `steinbergHarmonicSubmodule` and `symmetricHarmonicSubmodule` span
the entire newform kernel `ker (dualDegeneracy G)`. -/
theorem steinberg_sup_symmetric_eq_ker_dualDegeneracy
    (G : RegularShimuraGraph V E q) (h2 : IsUnit (2 : R)) :
    steinbergHarmonicSubmodule G R ⊔ symmetricHarmonicSubmodule G R =
      LinearMap.ker (dualDegeneracy G) := by
  refine le_antisymm (sup_le (steinbergHarmonicSubmodule_le_ker_dualDegeneracy G)
    (symmetricHarmonicSubmodule_le_ker_dualDegeneracy G)) ?_
  rcases h2 with ⟨u, hu⟩
  intro φ hφ
  have hu2 : (↑u⁻¹ : R) * 2 = 1 := by
    rw [← hu]
    exact u.inv_mul
  have hsplit :
      φ = (↑u⁻¹ : R) • (φ - atkinLehnerWq G φ) + (↑u⁻¹ : R) • (φ + atkinLehnerWq G φ) := by
    ext e
    calc
      φ e = ((↑u⁻¹ : R) * 2) * φ e := by rw [hu2, one_mul]
      _ = ↑u⁻¹ * (φ e - atkinLehnerWq G φ e) + ↑u⁻¹ * (φ e + atkinLehnerWq G φ e) := by ring
  rw [hsplit]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (sub_atkinLehnerWq_mem_steinberg_of_mem_ker G hφ))
    (Submodule.smul_mem _ _ (add_atkinLehnerWq_mem_symmetric_of_mem_ker G hφ))

end HarmonicSubmoduleTheorems

/-! ### Section 2: Oldspace $U_q$ Calculus, Eichler–Shimura Polynomial, and Sign Matching -/

section OldspaceAndLevelRaising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {q : ℕ}
variable {R : Type*} [CommRing R]

/-- **Exact $U_q$ Action on Oldforms**: $U_q(\alpha(f, g)) = \alpha(-g, q f + T_q g)$. -/
theorem iwahoriUq_twoDegeneracy (G : RegularShimuraGraph V E q) (f g : V → R) :
    iwahoriUq G (twoDegeneracy G (f, g)) =
      twoDegeneracy G (-g, (q : R) • f + vertexHecke G g) := by
  ext e
  rw [iwahoriUq_apply_eq_dualDegeneracy_sub, dualDegeneracy_twoDegeneracy]
  simp only [twoDegeneracy_apply, G.src_opp, G.tgt_opp, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Action of $U_q$ on first-component oldforms: $U_q(\alpha(f, 0)) = \alpha(0, q f)$. -/
theorem iwahoriUq_twoDegeneracy_fst (G : RegularShimuraGraph V E q) (f : V → R) :
    iwahoriUq G (twoDegeneracy G (f, 0)) = twoDegeneracy G (0, (q : R) • f) := by
  rw [iwahoriUq_twoDegeneracy, neg_zero, map_zero, add_zero]

/-- Action of $U_q$ on second-component oldforms: $U_q(\alpha(0, g)) = \alpha(-g, T_q g)$. -/
theorem iwahoriUq_twoDegeneracy_snd (G : RegularShimuraGraph V E q) (g : V → R) :
    iwahoriUq G (twoDegeneracy G (0, g)) = twoDegeneracy G (-g, vertexHecke G g) := by
  rw [iwahoriUq_twoDegeneracy, smul_zero, zero_add]

/-- **Universal Oldspace Eichler–Shimura Identity**:
$U_q^2(\alpha(f, g)) - U_q(\alpha(T_q f, T_q g)) + q\,\alpha(f, g) = 0$. -/
theorem iwahoriUq_sq_twoDegeneracy_sub_hecke_lift
    (G : RegularShimuraGraph V E q) (f g : V → R) :
    iwahoriUq G (iwahoriUq G (twoDegeneracy G (f, g))) -
        iwahoriUq G (twoDegeneracy G (vertexHecke G f, vertexHecke G g)) +
        (q : R) • twoDegeneracy G (f, g) = 0 := by
  rw [iwahoriUq_twoDegeneracy G f g,
    iwahoriUq_twoDegeneracy G (-g) ((q : R) • f + vertexHecke G g),
    iwahoriUq_twoDegeneracy G (vertexHecke G f) (vertexHecke G g)]
  ext e
  simp only [map_add, map_smul, twoDegeneracy_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- **Eichler–Shimura Quadratic Polynomial on $T_q$-Eigenspace Oldforms**: if $T_q f = a f$ and
$T_q g = a g$, then $(U_q^2 - a U_q + q\,\mathrm{id})(\alpha(f, g)) = 0$. -/
theorem eichlerShimura_quadratic_on_eigenpair
    (G : RegularShimuraGraph V E q) {f g : V → R} {a : R}
    (hf : vertexHecke G f = a • f) (hg : vertexHecke G g = a • g) :
    ((iwahoriUq (R := R) G ^ 2 - a • iwahoriUq (R := R) G +
        (q : R) • (LinearMap.id : Module.End R (E → R)))
      (twoDegeneracy G (f, g))) = 0 := by
  have huniv := iwahoriUq_sq_twoDegeneracy_sub_hecke_lift G f g
  have hpair : (vertexHecke G f, vertexHecke G g) = a • (f, g) := Prod.ext hf hg
  rw [hpair, map_smul, map_smul] at huniv
  simpa [pow_two, mul_apply_eq_comp] using huniv

/-- For any $T_q$-eigenform $f$ ($T_q f = a f$) and $c_1, c_2 \in R$, the oldform
$\alpha(c_1 f, c_2 f)$ is annihilated by $U_q^2 - a U_q + q\,\mathrm{id}$. -/
theorem eichlerShimura_quadratic_on_eigenform_span
    (G : RegularShimuraGraph V E q) {f : V → R} {a : R}
    (hf : vertexHecke G f = a • f) (c₁ c₂ : R) :
    ((iwahoriUq (R := R) G ^ 2 - a • iwahoriUq (R := R) G +
        (q : R) • (LinearMap.id : Module.End R (E → R)))
      (twoDegeneracy G (c₁ • f, c₂ • f))) = 0 := by
  refine eichlerShimura_quadratic_on_eigenpair G ?_ ?_
  · rw [map_smul, hf, smul_comm]
  · rw [map_smul, hf, smul_comm]

/-- **Ribet Level-Raising Sign Matching ($+1$ Case, Steinberg Membership)**: if
$T_q f = (q + 1) f$, then $\psi_+ := \alpha(f, -f)$ lies in `steinbergHarmonicSubmodule G R`. -/
theorem levelRaising_plus_mem_steinberg
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = ((q + 1 : ℕ) : R) • f) :
    twoDegeneracy G (f, -f) ∈ steinbergHarmonicSubmodule G R := by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · simp only [twoDegeneracy_apply, G.src_opp, G.tgt_opp, Pi.neg_apply]
    ring
  · have hgram := congrArg Prod.fst (dualDegeneracy_twoDegeneracy G f (-f))
    rw [map_neg, hf, add_neg_cancel] at hgram
    exact congrFun hgram v

/-- **Ribet Level-Raising Sign Matching ($+1$ Case, $\ker \alpha^*$)**: if $T_q f = (q + 1) f$,
then `dualDegeneracy G (twoDegeneracy G (f, -f)) = 0`. -/
theorem levelRaising_plus_dualDegeneracy_eq_zero
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = ((q + 1 : ℕ) : R) • f) :
    dualDegeneracy G (twoDegeneracy G (f, -f)) = 0 :=
  LinearMap.mem_ker.1
    (steinbergHarmonicSubmodule_le_ker_dualDegeneracy G (levelRaising_plus_mem_steinberg G hf))

/-- **Ribet Level-Raising Sign Matching ($+1$ Case, $U_q = +1$ Eigenvalue)**: if
$T_q f = (q + 1) f$, then `iwahoriUq G (twoDegeneracy G (f, -f)) = twoDegeneracy G (f, -f)`. -/
theorem levelRaising_plus_iwahoriUq_eq_self
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = ((q + 1 : ℕ) : R) • f) :
    iwahoriUq G (twoDegeneracy G (f, -f)) = twoDegeneracy G (f, -f) :=
  iwahoriUq_eq_self_of_mem_steinberg G (levelRaising_plus_mem_steinberg G hf)

/-- Unramified companion oldform eigenvalue at $T_q f = (q + 1) f$:
$U_q(\alpha(f, -q f)) = q\,\alpha(f, -q f)$. -/
theorem levelRaising_plus_companion_eigenvalue
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = ((q + 1 : ℕ) : R) • f) :
    iwahoriUq G (twoDegeneracy G (f, -((q : R) • f))) =
      (q : R) • twoDegeneracy G (f, -((q : R) • f)) := by
  rw [iwahoriUq_twoDegeneracy, neg_neg, map_neg, map_smul, hf]
  ext e
  simp only [twoDegeneracy_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- **Ribet Level-Raising Sign Matching ($-1$ Case, Symmetric Harmonic Membership)**: if
$T_q f = -(q + 1) f$, then $\psi_- := \alpha(f, f)$ lies in `symmetricHarmonicSubmodule G R`. -/
theorem levelRaising_minus_mem_symmetric
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = -(((q + 1 : ℕ) : R) • f)) :
    twoDegeneracy G (f, f) ∈ symmetricHarmonicSubmodule G R := by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · simp only [twoDegeneracy_apply, G.src_opp, G.tgt_opp]
    exact add_comm (f (G.tgt e)) (f (G.src e))
  · have hgram := congrArg Prod.fst (dualDegeneracy_twoDegeneracy G f f)
    rw [hf, add_neg_cancel] at hgram
    exact congrFun hgram v

/-- **Ribet Level-Raising Sign Matching ($-1$ Case, $\ker \alpha^*$)**: if $T_q f = -(q + 1) f$,
then `dualDegeneracy G (twoDegeneracy G (f, f)) = 0`. -/
theorem levelRaising_minus_dualDegeneracy_eq_zero
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = -(((q + 1 : ℕ) : R) • f)) :
    dualDegeneracy G (twoDegeneracy G (f, f)) = 0 :=
  LinearMap.mem_ker.1
    (symmetricHarmonicSubmodule_le_ker_dualDegeneracy G (levelRaising_minus_mem_symmetric G hf))

/-- **Ribet Level-Raising Sign Matching ($-1$ Case, $U_q = -1$ Eigenvalue)**: if
$T_q f = -(q + 1) f$, then `iwahoriUq G (twoDegeneracy G (f, f)) = -twoDegeneracy G (f, f)`. -/
theorem levelRaising_minus_iwahoriUq_eq_neg
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = -(((q + 1 : ℕ) : R) • f)) :
    iwahoriUq G (twoDegeneracy G (f, f)) = -twoDegeneracy G (f, f) :=
  iwahoriUq_eq_neg_of_mem_symmetric G (levelRaising_minus_mem_symmetric G hf)

/-- Unramified companion oldform eigenvalue at $T_q f = -(q + 1) f$:
`iwahoriUq G (twoDegeneracy G (f, (q : R) • f)) = -(q : R) • twoDegeneracy G (f, (q : R) • f)`. -/
theorem levelRaising_minus_companion_eigenvalue
    (G : RegularShimuraGraph V E q) {f : V → R}
    (hf : vertexHecke G f = -(((q + 1 : ℕ) : R) • f)) :
    iwahoriUq G (twoDegeneracy G (f, (q : R) • f)) =
      -((q : R) • twoDegeneracy G (f, (q : R) • f)) := by
  rw [iwahoriUq_twoDegeneracy, map_smul, hf]
  ext e
  simp only [twoDegeneracy_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

end OldspaceAndLevelRaising

/-! ### Section 3: Concrete Harmonic Cocycles ($q = 2, 3$) and Bipartite Kernel Sharpness -/

section ConcreteCocyclesAndSharpness

/-- First basis Steinberg harmonic cocycle $\eta_{01}$ on `thetaShimuraGraph 2` ($q = 2$). -/
def thetaCocycle01 (R : Type*) [CommRing R] (e : Bool × Fin 3) : R :=
  (if e.1 then -1 else 1) * (if e.2 = 0 then 1 else if e.2 = 1 then -1 else 0)

/-- Second basis Steinberg harmonic cocycle $\eta_{02}$ on `thetaShimuraGraph 2` ($q = 2$). -/
def thetaCocycle02 (R : Type*) [CommRing R] (e : Bool × Fin 3) : R :=
  (if e.1 then -1 else 1) * (if e.2 = 0 then 1 else if e.2 = 2 then -1 else 0)

/-- First basis $w_2$-symmetric harmonic cochain $\sigma_{01}$ on `thetaShimuraGraph 2`. -/
def thetaSymHarmonic01 (R : Type*) [CommRing R] (e : Bool × Fin 3) : R :=
  if e.2 = 0 then 1 else if e.2 = 1 then -1 else 0

/-- Second basis $w_2$-symmetric harmonic cochain $\sigma_{02}$ on `thetaShimuraGraph 2`. -/
def thetaSymHarmonic02 (R : Type*) [CommRing R] (e : Bool × Fin 3) : R :=
  if e.2 = 0 then 1 else if e.2 = 2 then -1 else 0

/-- `thetaCocycle01 R` belongs to `steinbergHarmonicSubmodule (thetaShimuraGraph 2) R`. -/
theorem thetaCocycle01_mem_steinberg (R : Type*) [CommRing R] :
    thetaCocycle01 R ∈ steinbergHarmonicSubmodule (thetaShimuraGraph 2) R := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro ⟨b, i⟩
    rw [thetaShimuraGraph_opp]
    cases b
    · dsimp [thetaCocycle01]
      ring
    · dsimp [thetaCocycle01]
      ring
  · rw [sum_outEdges_thetaShimuraGraph, Fin.sum_univ_three]
    dsimp [thetaCocycle01]
    ring

/-- `thetaCocycle02 R` belongs to `steinbergHarmonicSubmodule (thetaShimuraGraph 2) R`. -/
theorem thetaCocycle02_mem_steinberg (R : Type*) [CommRing R] :
    thetaCocycle02 R ∈ steinbergHarmonicSubmodule (thetaShimuraGraph 2) R := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro ⟨b, i⟩
    rw [thetaShimuraGraph_opp]
    cases b
    · dsimp [thetaCocycle02]
      ring
    · dsimp [thetaCocycle02]
      ring
  · rw [sum_outEdges_thetaShimuraGraph, Fin.sum_univ_three]
    dsimp [thetaCocycle02]
    ring

/-- `thetaCocycle01 R` and `thetaCocycle02 R` are $R$-linearly independent over any `CommRing R`. -/
theorem linearIndependent_thetaCocycles (R : Type*) [CommRing R] :
    LinearIndependent R ![thetaCocycle01 R, thetaCocycle02 R] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrFun hc (false, 1)
  have h2 := congrFun hc (false, 2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, thetaCocycle01, thetaCocycle02] at h1 h2
  intro i
  fin_cases i
  · exact neg_eq_zero.1 (by simpa using h1)
  · exact neg_eq_zero.1 (by simpa using h2)

/-- `thetaSymHarmonic01 R` belongs to `symmetricHarmonicSubmodule (thetaShimuraGraph 2) R`. -/
theorem thetaSymHarmonic01_mem_symmetric (R : Type*) [CommRing R] :
    thetaSymHarmonic01 R ∈ symmetricHarmonicSubmodule (thetaShimuraGraph 2) R := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro ⟨b, i⟩
    rw [thetaShimuraGraph_opp]
    rfl
  · rw [sum_outEdges_thetaShimuraGraph, Fin.sum_univ_three]
    dsimp [thetaSymHarmonic01]
    ring

/-- `thetaSymHarmonic02 R` belongs to `symmetricHarmonicSubmodule (thetaShimuraGraph 2) R`. -/
theorem thetaSymHarmonic02_mem_symmetric (R : Type*) [CommRing R] :
    thetaSymHarmonic02 R ∈ symmetricHarmonicSubmodule (thetaShimuraGraph 2) R := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro ⟨b, i⟩
    rw [thetaShimuraGraph_opp]
    rfl
  · rw [sum_outEdges_thetaShimuraGraph, Fin.sum_univ_three]
    dsimp [thetaSymHarmonic02]
    ring

/-- `thetaSymHarmonic01 R` and `thetaSymHarmonic02 R` are $R$-linearly independent. -/
theorem linearIndependent_thetaSymHarmonics (R : Type*) [CommRing R] :
    LinearIndependent R ![thetaSymHarmonic01 R, thetaSymHarmonic02 R] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrFun hc (false, 1)
  have h2 := congrFun hc (false, 2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, thetaSymHarmonic01, thetaSymHarmonic02] at h1 h2
  intro i
  fin_cases i
  · exact neg_eq_zero.1 (by simpa using h1)
  · exact neg_eq_zero.1 (by simpa using h2)

/-- Universal Eisenstein degeneracy kernel pair $(\mathbf{1}, -\mathbf{1}) \in R^V \times R^V$. -/
def eisensteinKernelPair (V R : Type*) [CommRing R] : (V → R) × (V → R) :=
  (fun _ ↦ 1, fun _ ↦ -1)

/-- Alternating bipartite sign function $\chi_{\pm} : \mathrm{Bool} \to R$ (`false ↦ 1`,
`true ↦ -1`). -/
def thetaSignFn (R : Type*) [CommRing R] (b : Bool) : R :=
  if b then -1 else 1

/-- Value of `thetaSignFn` at `false`. -/
@[simp]
theorem thetaSignFn_false (R : Type*) [CommRing R] :
    thetaSignFn R false = 1 :=
  rfl

/-- Value of `thetaSignFn` at `true`. -/
@[simp]
theorem thetaSignFn_true (R : Type*) [CommRing R] :
    thetaSignFn R true = -1 :=
  rfl

/-- Bipartite sign degeneracy kernel pair $(\chi_{\pm}, \chi_{\pm})$ on `Bool`. -/
def bipartiteSignKernelPair (R : Type*) [CommRing R] : (Bool → R) × (Bool → R) :=
  (thetaSignFn R, thetaSignFn R)

/-- On `thetaShimuraGraph q`, `thetaSignFn R` is a $T_q$-eigenform with eigenvalue $-(q + 1)$. -/
theorem vertexHecke_thetaSignFn (q : ℕ) (R : Type*) [CommRing R] :
    vertexHecke (thetaShimuraGraph q) (thetaSignFn R) =
      -(((q + 1 : ℕ) : R) • thetaSignFn R) := by
  ext v
  rw [vertexHecke_apply, sum_outEdges_thetaShimuraGraph]
  cases v
  · simp only [thetaShimuraGraph_tgt, Bool.not_false, thetaSignFn_true, thetaSignFn_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [thetaShimuraGraph_tgt, Bool.not_true, thetaSignFn_false, thetaSignFn_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Explicit $q = 2$ check of Ribet's sign matching on `thetaShimuraGraph 2`:
$T_2 \chi_{\pm} = -3 \chi_{\pm}$ and
$U_2 \alpha(\chi_{\pm}, \chi_{\pm}) = -\alpha(\chi_{\pm}, \chi_{\pm})$. -/
theorem thetaSign_levelRaising_q_two (R : Type*) [CommRing R] :
    vertexHecke (thetaShimuraGraph 2) (thetaSignFn R) = -(3 : R) • thetaSignFn R ∧
      iwahoriUq (thetaShimuraGraph 2)
          (twoDegeneracy (thetaShimuraGraph 2) (thetaSignFn R, thetaSignFn R)) =
        -twoDegeneracy (thetaShimuraGraph 2) (thetaSignFn R, thetaSignFn R) := by
  have hT := vertexHecke_thetaSignFn 2 R
  refine ⟨?_, levelRaising_minus_iwahoriUq_eq_neg (thetaShimuraGraph 2) hT⟩
  ext b
  have hb := congrFun hT b
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one] at hb ⊢
  calc
    vertexHecke (thetaShimuraGraph 2) (thetaSignFn R) b = -((2 + 1 : R) * thetaSignFn R b) := hb
    _ = -3 * thetaSignFn R b := by ring

/-- Explicit $q = 3$ check of Ribet's sign matching on `thetaShimuraGraph 3`:
$T_3 \chi_{\pm} = -4 \chi_{\pm}$ and
$U_3 \alpha(\chi_{\pm}, \chi_{\pm}) = -\alpha(\chi_{\pm}, \chi_{\pm})$. -/
theorem thetaSign_levelRaising_q_three (R : Type*) [CommRing R] :
    vertexHecke (thetaShimuraGraph 3) (thetaSignFn R) = -(4 : R) • thetaSignFn R ∧
      iwahoriUq (thetaShimuraGraph 3)
          (twoDegeneracy (thetaShimuraGraph 3) (thetaSignFn R, thetaSignFn R)) =
        -twoDegeneracy (thetaShimuraGraph 3) (thetaSignFn R, thetaSignFn R) := by
  have hT := vertexHecke_thetaSignFn 3 R
  refine ⟨?_, levelRaising_minus_iwahoriUq_eq_neg (thetaShimuraGraph 3) hT⟩
  ext b
  have hb := congrFun hT b
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one] at hb ⊢
  calc
    vertexHecke (thetaShimuraGraph 3) (thetaSignFn R) b = -((3 + 1 : R) * thetaSignFn R b) := hb
    _ = -4 * thetaSignFn R b := by ring

/-- On non-bipartite `tetrahedralShimuraGraph` ($K_4$, $q = 2$), $\alpha(f, g) = 0$ iff
$(f, g) = (c, -c)$ for a constant $c \in R$. -/
theorem mem_ker_twoDegeneracy_tetrahedral_iff
    {R : Type*} [CommRing R] (f g : Fin 4 → R) :
    (f, g) ∈ LinearMap.ker (twoDegeneracy (R := R) tetrahedralShimuraGraph) ↔
      ∃ c : R, f = (fun _ ↦ c) ∧ g = (fun _ ↦ -c) := by
  constructor
  · intro hker
    have hedge : ∀ (u v : Fin 4), u ≠ v → f u + g v = 0 := by
      intro u v huv
      have he := congrFun (LinearMap.mem_ker.1 hker) ⟨(u, v), huv⟩
      simpa [twoDegeneracy_apply] using he
    have hg1 : g 1 = -f 0 := eq_neg_of_add_eq_zero_right (hedge 0 1 (by decide))
    have hg2 : g 2 = -f 0 := eq_neg_of_add_eq_zero_right (hedge 0 2 (by decide))
    have hg3 : g 3 = -f 0 := eq_neg_of_add_eq_zero_right (hedge 0 3 (by decide))
    have hf1 : f 1 = f 0 := by
      rw [eq_neg_of_add_eq_zero_left (hedge 1 2 (by decide)), hg2, neg_neg]
    refine ⟨f 0, ?_, ?_⟩
    · ext u
      fin_cases u
      · rfl
      · exact hf1
      · change f 2 = f 0
        rw [eq_neg_of_add_eq_zero_left (hedge 2 1 (by decide)), hg1, neg_neg]
      · change f 3 = f 0
        rw [eq_neg_of_add_eq_zero_left (hedge 3 1 (by decide)), hg1, neg_neg]
    · ext v
      fin_cases v
      · change g 0 = -f 0
        rw [eq_neg_of_add_eq_zero_right (hedge 1 0 (by decide)), hf1]
      · exact hg1
      · exact hg2
      · exact hg3
  · rintro ⟨c, rfl, rfl⟩
    rw [LinearMap.mem_ker]
    ext e
    simp [twoDegeneracy_apply]

/-- On `tetrahedralShimuraGraph` ($K_4$), `ker twoDegeneracy` is spanned solely by
`eisensteinKernelPair (Fin 4) R`. -/
theorem ker_twoDegeneracy_tetrahedral_eq_span (R : Type*) [CommRing R] :
    LinearMap.ker (twoDegeneracy (R := R) tetrahedralShimuraGraph) =
      Submodule.span R {eisensteinKernelPair (Fin 4) R} := by
  ext ⟨f, g⟩
  rw [mem_ker_twoDegeneracy_tetrahedral_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨c, ?_⟩
    ext v
    · simp [eisensteinKernelPair]
    · simp [eisensteinKernelPair]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · ext v
      simpa [eisensteinKernelPair] using congrFun (congrArg Prod.fst hc.symm) v
    · ext v
      simpa [eisensteinKernelPair] using congrFun (congrArg Prod.snd hc.symm) v

/-- Explicit rank-$1$ $R$-linear isomorphism
`R ≃ₗ[R] ker (twoDegeneracy tetrahedralShimuraGraph)`. -/
def kerTwoDegeneracyTetrahedralEquiv (R : Type*) [CommRing R] :
    R ≃ₗ[R] LinearMap.ker (twoDegeneracy (R := R) tetrahedralShimuraGraph) where
  toFun c :=
    ⟨c • eisensteinKernelPair (Fin 4) R, by
      rw [ker_twoDegeneracy_tetrahedral_eq_span]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  invFun x := x.1.1 0
  map_add' c₁ c₂ := Subtype.ext (add_smul c₁ c₂ _)
  map_smul' r c := Subtype.ext (mul_smul r c _)
  left_inv c := by simp [eisensteinKernelPair]
  right_inv x := by
    rcases (mem_ker_twoDegeneracy_tetrahedral_iff x.1.1 x.1.2).1 x.2 with ⟨c, hf, hg⟩
    apply Subtype.ext
    change x.1.1 0 • eisensteinKernelPair (Fin 4) R = x.1
    have hc : x.1.1 0 = c := congrFun hf 0
    rw [hc]
    ext v
    · simp [hf, eisensteinKernelPair]
    · simp [hg, eisensteinKernelPair]

/-- Whenever $2 \in R^\times$, no nonzero symmetric pair `(f, f)` lies in
`ker (twoDegeneracy tetrahedralShimuraGraph)`. -/
theorem tetrahedral_symmetric_kernel_eq_zero
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {f : Fin 4 → R}
    (hker : twoDegeneracy tetrahedralShimuraGraph (f, f) = 0) :
    f = 0 := by
  rcases (mem_ker_twoDegeneracy_tetrahedral_iff f f).1 hker with ⟨c, hf, hg⟩
  have hcc : c = -c := (congrFun hf 0).symm.trans (congrFun hg 0)
  have h2c : (2 : R) * c = 0 := by
    calc
      (2 : R) * c = c + c := two_mul c
      _ = c + (-c) := congrArg (c + ·) hcc
      _ = 0 := add_neg_cancel c
  rcases h2 with ⟨u, hu⟩
  have hc : c = 0 := by
    calc
      c = (↑u⁻¹ * ↑u) * c := by simp
      _ = ↑u⁻¹ * ((2 : R) * c) := by rw [hu, mul_assoc]
      _ = 0 := by rw [h2c, mul_zero]
  rw [hf, hc]
  rfl

/-- Exact characterization of `ker (twoDegeneracy (thetaShimuraGraph q))` on bipartite $\Theta_q$:
$\alpha(f, g) = 0 \iff g(0) = -f(1) \land g(1) = -f(0)$. -/
theorem mem_ker_twoDegeneracy_theta_iff
    (q : ℕ) {R : Type*} [CommRing R] (f g : Bool → R) :
    (f, g) ∈ LinearMap.ker (twoDegeneracy (R := R) (thetaShimuraGraph q)) ↔
      g false = -f true ∧ g true = -f false := by
  constructor
  · intro hker
    have hfalse := congrFun (LinearMap.mem_ker.1 hker) (false, 0)
    have htrue := congrFun (LinearMap.mem_ker.1 hker) (true, 0)
    simp only [twoDegeneracy_apply, thetaShimuraGraph_src, thetaShimuraGraph_tgt, Bool.not_false,
      Bool.not_true, Pi.zero_apply] at hfalse htrue
    exact ⟨eq_neg_of_add_eq_zero_right htrue, eq_neg_of_add_eq_zero_right hfalse⟩
  · rintro ⟨hgf, hgt⟩
    rw [LinearMap.mem_ker]
    ext ⟨b, i⟩
    cases b
    · simp [twoDegeneracy_apply, hgt]
    · simp [twoDegeneracy_apply, hgf]

/-- Explicit rank-$2$ $R$-linear isomorphism
`(R × R) ≃ₗ[R] ker (twoDegeneracy (thetaShimuraGraph q))`. -/
def kerTwoDegeneracyThetaEquiv (q : ℕ) (R : Type*) [CommRing R] :
    (R × R) ≃ₗ[R] LinearMap.ker (twoDegeneracy (R := R) (thetaShimuraGraph q)) where
  toFun p :=
    ⟨(fun b ↦ if b then p.2 else p.1, fun b ↦ if b then -p.1 else -p.2), by
      rw [mem_ker_twoDegeneracy_theta_iff]
      simp⟩
  invFun x := (x.1.1 false, x.1.1 true)
  map_add' p₁ p₂ := by
    apply Subtype.ext
    ext b
    · cases b
      · simp
      · simp
    · cases b
      · dsimp
        ring
      · dsimp
        ring
  map_smul' c p := by
    apply Subtype.ext
    ext b
    · cases b
      · simp
      · simp
    · cases b
      · simp
      · simp
  left_inv p := by simp
  right_inv x := by
    rcases (mem_ker_twoDegeneracy_theta_iff q x.1.1 x.1.2).1 x.2 with ⟨hgf, hgt⟩
    apply Subtype.ext
    ext b
    · cases b
      · rfl
      · rfl
    · cases b
      · exact hgf.symm
      · exact hgt.symm

/-- Whenever $2 \in R^\times$, `eisensteinKernelPair Bool R` and `bipartiteSignKernelPair R` are
$R$-linearly independent. -/
theorem linearIndependent_theta_kernel_basis
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    LinearIndependent R ![eisensteinKernelPair Bool R, bipartiteSignKernelPair R] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfalse : c 0 * 1 + c 1 * 1 = 0 := by
    simpa [Fin.sum_univ_two, eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn] using
      congrFun (congrArg Prod.fst hc) false
  have htrue : c 0 * 1 + c 1 * (-1) = 0 := by
    simpa [Fin.sum_univ_two, eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn] using
      congrFun (congrArg Prod.fst hc) true
  rcases h2 with ⟨u, hu⟩
  intro i
  fin_cases i
  · have hsum : (2 : R) * c 0 = 0 := by
      calc
        (2 : R) * c 0 = (c 0 * 1 + c 1 * 1) + (c 0 * 1 + c 1 * (-1)) := by ring
        _ = 0 + 0 := by rw [hfalse, htrue]
        _ = 0 := add_zero 0
    calc
      c 0 = (↑u⁻¹ * ↑u) * c 0 := by simp
      _ = ↑u⁻¹ * ((2 : R) * c 0) := by rw [hu, mul_assoc]
      _ = 0 := by rw [hsum, mul_zero]
  · have hdiff : (2 : R) * c 1 = 0 := by
      calc
        (2 : R) * c 1 = (c 0 * 1 + c 1 * 1) - (c 0 * 1 + c 1 * (-1)) := by ring
        _ = 0 - 0 := by rw [hfalse, htrue]
        _ = 0 := sub_zero 0
    calc
      c 1 = (↑u⁻¹ * ↑u) * c 1 := by simp
      _ = ↑u⁻¹ * ((2 : R) * c 1) := by rw [hu, mul_assoc]
      _ = 0 := by rw [hdiff, mul_zero]

/-- Whenever $2 \in R^\times$, `ker (twoDegeneracy (thetaShimuraGraph q))` is spanned by
`eisensteinKernelPair Bool R` and `bipartiteSignKernelPair R`. -/
theorem ker_twoDegeneracy_theta_eq_span
    (q : ℕ) {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    LinearMap.ker (twoDegeneracy (R := R) (thetaShimuraGraph q)) =
      Submodule.span R {eisensteinKernelPair Bool R, bipartiteSignKernelPair R} := by
  rcases h2 with ⟨u, hu⟩
  ext ⟨f, g⟩
  rw [mem_ker_twoDegeneracy_theta_iff]
  constructor
  · rintro ⟨hgf, hgt⟩
    have hu2 : (↑u⁻¹ : R) * 2 = 1 := by
      rw [← hu]
      exact u.inv_mul
    have htwo_f0 : (↑u⁻¹ : R) * (f false + f true) + ↑u⁻¹ * (f false - f true) = f false := by
      calc
        (↑u⁻¹ : R) * (f false + f true) + ↑u⁻¹ * (f false - f true) =
            ((↑u⁻¹ : R) * 2) * f false := by ring
        _ = f false := by rw [hu2, one_mul]
    have htwo_f1 : (↑u⁻¹ : R) * (f false + f true) - ↑u⁻¹ * (f false - f true) = f true := by
      calc
        (↑u⁻¹ : R) * (f false + f true) - ↑u⁻¹ * (f false - f true) =
            ((↑u⁻¹ : R) * 2) * f true := by ring
        _ = f true := by rw [hu2, one_mul]
    have hdecomp :
        (f, g) =
          (↑u⁻¹ * (f false + f true)) • eisensteinKernelPair Bool R +
            (↑u⁻¹ * (f false - f true)) • bipartiteSignKernelPair R := by
      ext b
      · cases b
        · simpa [eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn] using htwo_f0.symm
        · simpa [eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn, sub_eq_add_neg]
            using htwo_f1.symm
      · cases b
        · calc
            g false = -f true := hgf
            _ = -((↑u⁻¹ : R) * (f false + f true) - ↑u⁻¹ * (f false - f true)) :=
              congrArg Neg.neg htwo_f1.symm
            _ = ((↑u⁻¹ * (f false + f true)) • eisensteinKernelPair Bool R +
                  (↑u⁻¹ * (f false - f true)) • bipartiteSignKernelPair R).2 false := by
              dsimp [eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn]
              ring
        · calc
            g true = -f false := hgt
            _ = -((↑u⁻¹ : R) * (f false + f true) + ↑u⁻¹ * (f false - f true)) :=
              congrArg Neg.neg htwo_f0.symm
            _ = ((↑u⁻¹ * (f false + f true)) • eisensteinKernelPair Bool R +
                  (↑u⁻¹ * (f false - f true)) • bipartiteSignKernelPair R).2 true := by
              dsimp [eisensteinKernelPair, bipartiteSignKernelPair, thetaSignFn]
              ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hmem
    have hker :
        Submodule.span R {eisensteinKernelPair Bool R, bipartiteSignKernelPair R} ≤
          LinearMap.ker (twoDegeneracy (R := R) (thetaShimuraGraph q)) := by
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · rw [SetLike.mem_coe, mem_ker_twoDegeneracy_theta_iff]
        simp [eisensteinKernelPair]
      · rw [SetLike.mem_coe, mem_ker_twoDegeneracy_theta_iff]
        simp [bipartiteSignKernelPair, thetaSignFn]
    exact (mem_ker_twoDegeneracy_theta_iff q f g).1 (hker hmem)

/-- **Bipartite vs. Non-Bipartite Kernel Sharpness over $\mathbb{Q}$ at $q = 2$**: on $K_4$, every
symmetric pair `(f, f)` in `ker twoDegeneracy` vanishes, whereas on $\Theta_2$,
`bipartiteSignKernelPair ℚ ≠ 0` lies in `ker twoDegeneracy` linearly independent of `(1, -1)`. -/
theorem bipartite_vs_nonbipartite_kernel_sharpness_rat :
    (∀ f : Fin 4 → ℚ, twoDegeneracy tetrahedralShimuraGraph (f, f) = 0 → f = 0) ∧
      bipartiteSignKernelPair ℚ ≠ 0 ∧
      twoDegeneracy (thetaShimuraGraph 2) (bipartiteSignKernelPair ℚ) = 0 ∧
      LinearIndependent ℚ ![eisensteinKernelPair Bool ℚ, bipartiteSignKernelPair ℚ] := by
  have h2 : IsUnit (2 : ℚ) := ⟨⟨2, 1 / 2, by norm_num, by norm_num⟩, rfl⟩
  refine ⟨fun f hf ↦ tetrahedral_symmetric_kernel_eq_zero h2 hf, ?_, ?_,
    linearIndependent_theta_kernel_basis h2⟩
  · intro hzero
    have hval : (1 : ℚ) = 0 := congrFun (congrArg Prod.fst hzero) false
    exact one_ne_zero hval
  · exact LinearMap.mem_ker.1
      ((mem_ker_twoDegeneracy_theta_iff 2 (thetaSignFn ℚ) (thetaSignFn ℚ)).2
        (by simp [thetaSignFn]))

/-- **Bipartite vs. Non-Bipartite Kernel Sharpness over $\mathbb{Z}/5\mathbb{Z}$ at $q = 2$**: the
same $1$-dimensional vs. $2$-dimensional degeneracy kernel dichotomy holds over `ZMod 5`. -/
theorem bipartite_vs_nonbipartite_kernel_sharpness_zmod5 :
    (∀ f : Fin 4 → ZMod 5, twoDegeneracy tetrahedralShimuraGraph (f, f) = 0 → f = 0) ∧
      bipartiteSignKernelPair (ZMod 5) ≠ 0 ∧
      twoDegeneracy (thetaShimuraGraph 2) (bipartiteSignKernelPair (ZMod 5)) = 0 ∧
      LinearIndependent (ZMod 5)
        ![eisensteinKernelPair Bool (ZMod 5), bipartiteSignKernelPair (ZMod 5)] := by
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  refine ⟨fun f hf ↦ tetrahedral_symmetric_kernel_eq_zero h2 hf, ?_, ?_,
    linearIndependent_theta_kernel_basis h2⟩
  · intro hzero
    have hval : (1 : ZMod 5) = 0 := congrFun (congrArg Prod.fst hzero) false
    revert hval
    decide
  · exact LinearMap.mem_ker.1
      ((mem_ker_twoDegeneracy_theta_iff 2 (thetaSignFn (ZMod 5)) (thetaSignFn (ZMod 5))).2
        (by simp [thetaSignFn]))

end ConcreteCocyclesAndSharpness

end NumberTheory.GaloisRepresentations.BruhatTitsDegeneracy
