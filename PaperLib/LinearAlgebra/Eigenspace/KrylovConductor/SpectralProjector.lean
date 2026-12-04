module

public import PaperLib.LinearAlgebra.Eigenspace.KrylovConductor.Conductor

import PaperLib.LinearAlgebra.Eigenspace.Dual

/-!
# Bézout Spectral Projectors, Local Root Detection, and Adjoint Stabilization

For an endomorphism $f \in \mathrm{End}_K(V)$ on a finite-dimensional vector space $V$ over an
arbitrary field $K$ and any scalar $\mu \in K$, writing the minimal polynomial in the factored form
$\mu_{K, f} = (X - C(\mu))^n q$ with $n = \mathrm{mult}_\mu(\mu_{K, f})$ and $q(\mu) \neq 0$
yields coprime polynomials $(X - C(\mu))^n$ and $q$ in $K[X]$. Choosing Bézout cofactors
$u (X - C(\mu))^n + v q = 1$, the spectral projection polynomial
$P_{f, \mu} \coloneqq v q \in K[X]$ defines the canonical generalized-eigenspace projector
\[
  \pi_{f, \mu} \coloneqq P_{f, \mu}(f) \in K[f] \le \mathrm{End}_K(V)
\]
onto $E_\mu^\infty(f)$ along the stable generalized eigenrange $R_\mu^\infty(f)$, with
complementary factorization $1 - \pi_{f, \mu} = u(f)(f - \mu \cdot \mathrm{id}_V)^n$.

Combining $\pi_{f, \mu}$ with the local Krylov minimal polynomial $\mu_{f, v}$ and difference
quotients yields exact local root detection: $\pi_{f, \mu}(v) \neq 0$ if and only if $\mu$ is a
root of $\mu_{f, v}$, and the nonzero $\mu$-eigenvectors of $f$ are precisely the
difference-quotient evaluates $\mu_{f, v}^{[\mu]}(f)(v)$ over vectors $v$ with
$\mu_{f, v}(\mu) = 0$. Over `RCLike` inner product spaces $E$, orthogonal complementation
identifies $\ker(\mathrm{id}_E - \pi_{f, \mu}^*) =
\ker((f^* - \overline{\mu} \cdot \mathrm{id}_E)^{\dim E})$ and
$\mathrm{im}((f - \mu \cdot \mathrm{id}_E)^k)^\perp =
\ker((f^* - \overline{\mu} \cdot \mathrm{id}_E)^k)$.

## Main definitions

- `PaperLib.Module.End.genEigenspaceProjPoly`,
  `PaperLib.Module.End.complGenEigenspaceProjFactorPoly`,
  `PaperLib.Module.End.genEigenspaceProj`: Bézout spectral projection polynomial, complementary
  cofactor polynomial, and spectral projection endomorphism $\pi_{f, \mu}$.

## Main results

- `PaperLib.Module.End.genEigenspaceProj_mem_adjoin`,
  `PaperLib.Module.End.commute_self_genEigenspaceProj`,
  `PaperLib.Module.End.isIdempotentElem_genEigenspaceProj`,
  `PaperLib.Module.End.range_genEigenspaceProj`, `PaperLib.Module.End.ker_genEigenspaceProj`,
  `PaperLib.Module.End.one_sub_genEigenspaceProj_eq`,
  `PaperLib.Module.End.genEigenspaceProj_eq_zero_iff`: polynomial algebra membership,
  self-commutation, idempotency, image $E_\mu^\infty(f)$, kernel $R_\mu^\infty(f)$, complementary
  factorization, and vanishing equivalence.
- `PaperLib.Module.End.genEigenspaceProj_apply_ne_zero_iff`,
  `PaperLib.Module.End.hasEigenvector_iff_exists_aeval_diffQuot_krylovMinpoly`,
  `PaperLib.Module.End.mem_eigenspace_iff_exists_aeval_diffQuot_krylovMinpoly`,
  `PaperLib.Module.End.eigenspace_eq_span_aeval_diffQuot_krylovMinpoly`: local Krylov root
  detection and difference-quotient characterization of $\mu$-eigenvectors and eigenspaces.
- `PaperLib.Module.End.range_one_sub_genEigenspaceProj`,
  `PaperLib.Module.End.ker_one_sub_dualMap_genEigenspaceProj`,
  `PaperLib.Module.End.orthogonal_range_sub_smul_pow`,
  `PaperLib.Module.End.ker_one_sub_adjoint_genEigenspaceProj`,
  `PaperLib.Module.End.ker_one_sub_adjoint_genEigenspaceProj_eq_maxGenEigenspace`: complementary
  range, dual-map, and Hilbert-adjoint kernel identifications.

## References

- S. Roman, *Advanced Linear Algebra*, Springer, 2007, doi:10.1007/978-0-387-72831-5.
- N. Bourbaki, *Algebra. II. Chapters 4–7*, Springer-Verlag, 1990, ISBN 3-540-19375-8.
- T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
- J. Liesen and Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford
  University Press, 2012, doi:10.1093/acprof:oso/9780199655410.001.0001.
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End
open _root_.Polynomial
open PaperLib.Polynomial

/-! ### Bézout spectral projector for generalized eigenspaces -/

section Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma aeval_X_sub_C_eq (f : End K V) (μ : K) :
    aeval f (X - C μ) = f - μ • (1 : End K V) := by
  simp [Algebra.algebraMap_eq_smul_one]

private lemma aeval_pow_mul_divByMonic_minpoly (f : End K V) (μ : K) :
    aeval f ((X - C μ) ^ rootMultiplicity μ (minpoly K f) *
      (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f))) = 0 := by
  rw [Polynomial.pow_mul_divByMonic_rootMultiplicity_eq, minpoly.aeval]

end Helpers

section SpectralProjector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For every finite-dimensional endomorphism $f \in \mathrm{End}_K(V)$ and scalar $\mu \in K$,
$(X - C(\mu))^{\mathrm{mult}_\mu(\mu_{K, f})}$ and $\mu_{K, f} /_m (X -
C(\mu))^{\mathrm{mult}_\mu(\mu_{K, f})}$ are coprime in $K[X]$. -/
theorem isCoprime_X_sub_C_pow_rootMultiplicity_minpoly (f : End K V) (μ : K) :
    IsCoprime ((X - C μ) ^ rootMultiplicity μ (minpoly K f))
      (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f)) := by
  have hne : minpoly K f ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral f)
  have hq_eval : (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f)).eval μ ≠ 0 :=
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero μ hne
  have hq_ndvd : ¬ (X - C μ) ∣ (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f)) :=
    mt dvd_iff_isRoot.mp hq_eval
  exact ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hq_ndvd).pow_left

/-- The Bézout spectral projection polynomial $P_{f, \mu} = v q \in K[X]$ associated to the
coprime factorization $\mu_{K, f} = (X - C(\mu))^n q$ ($n = \mathrm{mult}_\mu(\mu_{K, f})$),
where $u (X - C(\mu))^n + v q = 1$. -/
noncomputable def genEigenspaceProjPoly (f : End K V) (μ : K) : K[X] :=
  (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ).choose_spec.choose *
    (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f))

/-- Definitional unfolding of `PaperLib.Module.End.genEigenspaceProjPoly`. -/
theorem genEigenspaceProjPoly_def (f : End K V) (μ : K) :
    genEigenspaceProjPoly f μ =
      (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ).choose_spec.choose *
        (minpoly K f /ₘ (X - C μ) ^ rootMultiplicity μ (minpoly K f)) := by rfl

/-- The Bézout cofactor polynomial $u \in K[X]$ satisfying
$u (X - C(\mu))^n + P_{f, \mu} = 1$, where $n = \mathrm{mult}_\mu(\mu_{K, f})$. -/
noncomputable def complGenEigenspaceProjFactorPoly (f : End K V) (μ : K) : K[X] :=
  (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ).choose

/-- Definitional unfolding of `PaperLib.Module.End.complGenEigenspaceProjFactorPoly`. -/
theorem complGenEigenspaceProjFactorPoly_def (f : End K V) (μ : K) :
    complGenEigenspaceProjFactorPoly f μ =
      (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ).choose := by rfl

/-- Bézout identity linking `complGenEigenspaceProjFactorPoly` and `genEigenspaceProjPoly`:
$u (X - C(\mu))^n + P_{f, \mu} = 1$. -/
theorem complGenEigenspaceProjFactorPoly_mul_add_genEigenspaceProjPoly
    (f : End K V) (μ : K) :
    complGenEigenspaceProjFactorPoly f μ *
        (X - C μ) ^ rootMultiplicity μ (minpoly K f) +
      genEigenspaceProjPoly f μ = 1 :=
  (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ).choose_spec.choose_spec

/-- Polynomial factorization of $1 - P_{f, \mu}$:
$1 - P_{f, \mu} = u (X - C(\mu))^{\mathrm{mult}_\mu(\mu_{K, f})}$. -/
theorem one_sub_genEigenspaceProjPoly_eq (f : End K V) (μ : K) :
    1 - genEigenspaceProjPoly f μ =
      complGenEigenspaceProjFactorPoly f μ *
        (X - C μ) ^ rootMultiplicity μ (minpoly K f) := by
  symm
  exact eq_sub_of_add_eq (complGenEigenspaceProjFactorPoly_mul_add_genEigenspaceProjPoly f μ)

/-- The Bézout spectral projection endomorphism $\pi_{f, \mu} \coloneqq P_{f, \mu}(f) \in
\mathrm{End}_K(V)$ onto the maximal generalized $\mu$-eigenspace $E_\mu^\infty(f)$ along the
stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$. -/
noncomputable def genEigenspaceProj (f : End K V) (μ : K) : End K V :=
  aeval f (genEigenspaceProjPoly f μ)

/-- Definitional unfolding of `PaperLib.Module.End.genEigenspaceProj`. -/
theorem genEigenspaceProj_def (f : End K V) (μ : K) :
    genEigenspaceProj f μ = aeval f (genEigenspaceProjPoly f μ) := by rfl

/-- The spectral projection $\pi_{f, \mu}$ lies in the generated polynomial subalgebra $K[f]$. -/
theorem genEigenspaceProj_mem_adjoin (f : End K V) (μ : K) :
    genEigenspaceProj f μ ∈ Algebra.adjoin K ({f} : Set (End K V)) := by
  rw [genEigenspaceProj_def, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨genEigenspaceProjPoly f μ, rfl⟩

/-- Every endomorphism $f$ commutes with its spectral projection $\pi_{f, \mu}$. -/
theorem commute_self_genEigenspaceProj (f : End K V) (μ : K) :
    Commute f (genEigenspaceProj f μ) :=
  (commute_aeval_left (Commute.refl f) (genEigenspaceProjPoly f μ)).symm

/-- Every spectral projection $\pi_{f, \mu}$ is idempotent ($\pi_{f, \mu}^2 = \pi_{f, \mu}$). -/
theorem isIdempotentElem_genEigenspaceProj (f : End K V) (μ : K) :
    IsIdempotentElem (genEigenspaceProj f μ) := by
  rw [genEigenspaceProj_def, genEigenspaceProjPoly_def]
  exact isIdempotentElem_aeval_of_bezout
    (complGenEigenspaceProjFactorPoly_mul_add_genEigenspaceProjPoly f μ)
    (aeval_pow_mul_divByMonic_minpoly f μ)

/-- The image of the spectral projection $\pi_{f, \mu}$ equals the maximal generalized
$\mu$-eigenspace $E_\mu^\infty(f)$. -/
theorem range_genEigenspaceProj (f : End K V) (μ : K) :
    LinearMap.range (genEigenspaceProj f μ) = f.maxGenEigenspace μ := by
  rw [genEigenspaceProj_def, genEigenspaceProjPoly_def,
    range_aeval_of_bezout
      (complGenEigenspaceProjFactorPoly_mul_add_genEigenspaceProjPoly f μ)
      (aeval_pow_mul_divByMonic_minpoly f μ),
    map_pow, aeval_X_sub_C_eq, ← genEigenspace_nat,
    ← f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ]

/-- The kernel of the spectral projection $\pi_{f, \mu}$ equals the stable generalized
$\mu$-eigenrange $R_\mu^\infty(f)$. -/
theorem ker_genEigenspaceProj (f : End K V) (μ : K) :
    LinearMap.ker (genEigenspaceProj f μ) = f.genEigenrange μ ⊤ := by
  set n := rootMultiplicity μ (minpoly K f)
  set q := minpoly K f /ₘ (X - C μ) ^ n
  have hker_q : LinearMap.ker (genEigenspaceProj f μ) = LinearMap.ker (aeval f q) := by
    rw [genEigenspaceProj_def, genEigenspaceProjPoly_def]
    exact ker_aeval_of_bezout
      (complGenEigenspaceProjFactorPoly_mul_add_genEigenspaceProjPoly f μ)
      (aeval_pow_mul_divByMonic_minpoly f μ)
  rw [hker_q]
  have hle : f.genEigenrange μ ⊤ ≤ LinearMap.ker (aeval f q) := by
    intro x hx
    have hxn : x ∈ f.genEigenrange μ n := f.genEigenrange_anti μ le_top hx
    rw [genEigenrange_nat, LinearMap.mem_range] at hxn
    obtain ⟨y, rfl⟩ := hxn
    rw [LinearMap.mem_ker, ← aeval_X_sub_C_eq, ← map_pow, ← mul_apply_eq_comp, ← map_mul,
      mul_comm, Polynomial.pow_mul_divByMonic_rootMultiplicity_eq, minpoly.aeval,
      LinearMap.zero_apply]
  have hc_top : IsCompl (f.maxGenEigenspace μ) (f.genEigenrange μ ⊤) :=
    f.isCompl_maxGenEigenspace_genEigenrange_top μ
  have hc_q : IsCompl (f.maxGenEigenspace μ) (LinearMap.ker (aeval f q)) := by
    rw [f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ, genEigenspace_nat,
      ← aeval_X_sub_C_eq, ← map_pow]
    exact isCompl_ker_aeval_of_isCoprime_of_aeval_mul_eq_zero
      (isCoprime_X_sub_C_pow_rootMultiplicity_minpoly f μ) (aeval_pow_mul_divByMonic_minpoly f μ)
  refine le_antisymm ?_ hle
  intro x hx
  have hsum : x ∈ f.maxGenEigenspace μ ⊔ f.genEigenrange μ ⊤ := by
    rw [hc_top.codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hsum
  have hy_ker : y ∈ LinearMap.ker (aeval f q) := by
    have hsub := (LinearMap.ker (aeval f q)).sub_mem hx (hle hz)
    simpa using hsub
  have hy0 : y = 0 := (Submodule.disjoint_def.mp hc_q.disjoint) y hy hy_ker
  simpa [hy0] using hz

private lemma genEigenrange_top_eq_of_genEigenspace_eq_max {f : End K V} {μ : K} {k : ℕ}
    (hk : f.genEigenspace μ k = f.maxGenEigenspace μ) :
    f.genEigenrange μ ⊤ = f.genEigenrange μ k := by
  let m : ℕ := k + 1
  have hk1 : f.genEigenspace μ m = f.maxGenEigenspace μ := by
    refine le_antisymm (f.genEigenspace_le_maximal μ m) ?_
    rw [← hk]
    exact (f.genEigenspace μ).monotone (by simp [m])
  have hfin1 := LinearMap.finrank_range_add_finrank_ker ((f - μ • (1 : End K V)) ^ m)
  have hfin0 := LinearMap.finrank_range_add_finrank_ker ((f - μ • (1 : End K V)) ^ k)
  rw [← genEigenrange_nat, ← genEigenspace_nat] at hfin1 hfin0
  rw [hk1] at hfin1
  rw [hk] at hfin0
  have hdim : Module.finrank K (f.genEigenrange μ m) =
      Module.finrank K (f.genEigenrange μ k) := by omega
  have hr : f.genEigenrange μ m = f.genEigenrange μ k :=
    Submodule.eq_of_le_of_finrank_eq (f.genEigenrange_anti μ (by simp [m])) hdim
  exact genEigenrange_top_eq_of_genEigenrange_succ_eq hr

/-- The stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$ stabilizes at
$n = \mathrm{mult}_\mu(\mu_{K, f})$. -/
theorem genEigenrange_top_eq_genEigenrange_rootMultiplicity_minpoly (f : End K V) (μ : K) :
    f.genEigenrange μ ⊤ = f.genEigenrange μ (rootMultiplicity μ (minpoly K f)) :=
  genEigenrange_top_eq_of_genEigenspace_eq_max
    (f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ).symm

/-- The stable generalized $\mu$-eigenrange $R_\mu^\infty(f)$ stabilizes at
$d = \dim_K V$. -/
theorem genEigenrange_top_eq_genEigenrange_finrank (f : End K V) (μ : K) :
    f.genEigenrange μ ⊤ = f.genEigenrange μ (Module.finrank K V) :=
  genEigenrange_top_eq_of_genEigenspace_eq_max
    (f.maxGenEigenspace_eq_genEigenspace_finrank μ).symm

/-- Complementary operator factorization:
$\mathrm{id}_V - \pi_{f, \mu} = u(f) \circ (f - \mu \cdot \mathrm{id}_V)^n$, where
$u$ is the Bézout cofactor polynomial and $n = \mathrm{mult}_\mu(\mu_{K, f})$. -/
theorem one_sub_genEigenspaceProj_eq (f : End K V) (μ : K) :
    1 - genEigenspaceProj f μ =
      aeval f (complGenEigenspaceProjFactorPoly f μ) *
        (f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) := by
  calc
    1 - genEigenspaceProj f μ
      = aeval f (1 : K[X]) - aeval f (genEigenspaceProjPoly f μ) := by
        simp [genEigenspaceProj_def]
    _ = aeval f (1 - genEigenspaceProjPoly f μ) := by rw [← map_sub]
    _ = aeval f (complGenEigenspaceProjFactorPoly f μ) *
          (f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) := by
        rw [one_sub_genEigenspaceProjPoly_eq, map_mul, map_pow, aeval_X_sub_C_eq]

/-- On $x \in E_\mu^\infty(f)$, the spectral projection $\pi_{f, \mu}$ acts as the identity. -/
theorem genEigenspaceProj_apply_of_mem_maxGenEigenspace {f : End K V} {μ : K} {x : V}
    (hx : x ∈ f.maxGenEigenspace μ) :
    genEigenspaceProj f μ x = x := by
  rw [← range_genEigenspaceProj f μ] at hx
  obtain ⟨y, rfl⟩ := hx
  exact LinearMap.congr_fun (isIdempotentElem_genEigenspaceProj f μ).eq y

/-- On $x \in R_\mu^\infty(f)$, the spectral projection $\pi_{f, \mu}$ vanishes. -/
theorem genEigenspaceProj_apply_eq_zero_of_mem_genEigenrange_top {f : End K V} {μ : K} {x : V}
    (hx : x ∈ f.genEigenrange μ ⊤) :
    genEigenspaceProj f μ x = 0 := by
  rw [← ker_genEigenspaceProj f μ] at hx
  exact LinearMap.mem_ker.mp hx

/-- The spectral projection $\pi_{f, \mu}$ vanishes identically if and only if $\mu$ is not a root
of $\mu_{K, f}$. -/
theorem genEigenspaceProj_eq_zero_iff (f : End K V) (μ : K) :
    genEigenspaceProj f μ = 0 ↔ ¬ (minpoly K f).IsRoot μ := by
  rw [← LinearMap.range_eq_bot, range_genEigenspaceProj f μ,
    f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ]
  refine ⟨fun hbot hroot ↦ ?_, fun hnroot ↦ ?_⟩
  · have heig : f.HasEigenvalue μ := hasEigenvalue_of_isRoot hroot
    have hle : f.eigenspace μ ≤ f.genEigenspace μ (rootMultiplicity μ (minpoly K f)) :=
      (f.genEigenspace μ).monotone (Order.one_le_iff_pos.mpr (Nat.cast_pos.mpr
        ((rootMultiplicity_pos (minpoly.ne_zero (LinearMap.isIntegral f))).mpr hroot)))
    rw [hbot, le_bot_iff] at hle
    exact heig hle
  · rw [Polynomial.rootMultiplicity_eq_zero hnroot, Nat.cast_zero, genEigenspace_zero]

/-- The spectral projection $\pi_{f, \mu}$ is nonzero if and only if $\mu$ is a root of
$\mu_{K, f}$. -/
theorem genEigenspaceProj_ne_zero_iff (f : End K V) (μ : K) :
    genEigenspaceProj f μ ≠ 0 ↔ (minpoly K f).IsRoot μ := by
  rw [ne_eq, genEigenspaceProj_eq_zero_iff f μ, not_not]

/-- Local root detection: $\pi_{f, \mu}(v) \neq 0$ if and only if $\mu$ is a root of the Krylov
minimal polynomial $\mu_{f, v}$. -/
theorem genEigenspaceProj_apply_ne_zero_iff (f : End K V) (μ : K) (v : V) :
    genEigenspaceProj f μ v ≠ 0 ↔ (krylovMinpoly f v).IsRoot μ := by
  set n := rootMultiplicity μ (minpoly K f)
  refine ⟨fun hne ↦ ?_, fun hroot h0 ↦ ?_⟩
  · by_contra hnroot
    have hndvd : ¬ (X - C μ) ∣ krylovMinpoly f v := mt dvd_iff_isRoot.mp hnroot
    have hcop : IsCoprime ((X - C μ) ^ n) (krylovMinpoly f v) :=
      ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hndvd).pow_left
    have hmem1 : genEigenspaceProj f μ v ∈ LinearMap.ker (aeval f ((X - C μ) ^ n)) := by
      rw [map_pow, aeval_X_sub_C_eq, ← genEigenspace_nat,
        ← f.maxGenEigenspace_eq_genEigenspace_rootMultiplicity_minpoly μ,
        ← range_genEigenspaceProj f μ]
      exact LinearMap.mem_range_self _ v
    have hmem2 : genEigenspaceProj f μ v ∈ LinearMap.ker (aeval f (krylovMinpoly f v)) := by
      rw [LinearMap.mem_ker, genEigenspaceProj_def, ← mul_apply_eq_comp, ← map_mul, mul_comm,
        map_mul, mul_apply_eq_comp, aeval_krylovMinpoly_apply f v, map_zero]
    exact hne ((Submodule.disjoint_def.mp (f.disjoint_ker_aeval_of_isCoprime hcop))
      _ hmem1 hmem2)
  · have hmin_root : (minpoly K f).IsRoot μ := by
      rw [← dvd_iff_isRoot]
      exact (dvd_iff_isRoot.mpr hroot).trans (krylovMinpoly_dvd_minpoly f v)
    have hn_pos : 1 ≤ n :=
      (rootMultiplicity_pos (minpoly.ne_zero (LinearMap.isIntegral f))).mpr hmin_root
    have hv_eq : v = (1 - genEigenspaceProj f μ) v := by
      rw [LinearMap.sub_apply, one_apply_eq_self, h0, sub_zero]
    have hdiff_ne : aeval f (diffQuot (krylovMinpoly f v) μ) v ≠ 0 :=
      aeval_diffQuot_krylovMinpoly_ne_zero f hroot
    have hdiff_zero : aeval f (diffQuot (krylovMinpoly f v) μ) v = 0 := by
      set q := diffQuot (krylovMinpoly f v) μ
      have hmul : q * (X - C μ) = krylovMinpoly f v := by
        rw [diffQuot_mul_X_sub_C, hroot.eq_zero, C_0, sub_zero]
      have hpow : (f - μ • (1 : End K V)) ^ n =
          (f - μ • (1 : End K V)) ^ (n - 1) * (f - μ • (1 : End K V)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
      have hv_fac : v = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
          (f - μ • (1 : End K V)) ^ (n - 1) * (f - μ • (1 : End K V))) v := by
        calc
          v = (1 - genEigenspaceProj f μ) v := hv_eq
          _ = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
                (f - μ • (1 : End K V)) ^ n) v := by
              rw [one_sub_genEigenspaceProj_eq f μ]
          _ = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
                (f - μ • (1 : End K V)) ^ (n - 1) * (f - μ • (1 : End K V))) v := by
              rw [hpow, mul_assoc]
      have hcomm : Commute (aeval f q)
          (aeval f (complGenEigenspaceProjFactorPoly f μ) *
            (f - μ • (1 : End K V)) ^ (n - 1)) := by
        rw [← aeval_X_sub_C_eq, ← map_pow, ← map_mul]
        exact (Commute.all q _).map (aeval f)
      calc
        aeval f q v
          = (aeval f q * (aeval f (complGenEigenspaceProjFactorPoly f μ) *
              (f - μ • (1 : End K V)) ^ (n - 1) * (f - μ • (1 : End K V)))) v := by
              conv_lhs => rw [hv_fac]
              rfl
        _ = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
              (f - μ • (1 : End K V)) ^ (n - 1) *
              (aeval f q * (f - μ • (1 : End K V)))) v := by
              rw [← mul_assoc, hcomm.eq, mul_assoc]
        _ = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
              (f - μ • (1 : End K V)) ^ (n - 1))
              ((aeval f q * (f - μ • (1 : End K V))) v) := rfl
        _ = (aeval f (complGenEigenspaceProjFactorPoly f μ) *
              (f - μ • (1 : End K V)) ^ (n - 1)) (aeval f (krylovMinpoly f v) v) := by
              rw [← aeval_X_sub_C_eq, ← map_mul, hmul]
        _ = 0 := by rw [aeval_krylovMinpoly_apply f v, map_zero]
    exact hdiff_ne hdiff_zero

/-- Vanishing characterization of $\pi_{f, \mu}(v)$:
$\pi_{f, \mu}(v) = 0$ if and only if $\mu$ is not a root of $\mu_{f, v}$. -/
theorem genEigenspaceProj_apply_eq_zero_iff (f : End K V) (μ : K) (v : V) :
    genEigenspaceProj f μ v = 0 ↔ ¬ (krylovMinpoly f v).IsRoot μ := by
  rw [← not_iff_not, not_not]
  exact genEigenspaceProj_apply_ne_zero_iff f μ v

/-- Difference-quotient characterization of $\mu$-eigenvectors: a vector $u \in V$ satisfies
`f.HasEigenvector μ u` ($u \in E_\mu(f)$ and $u \neq 0$) if and only if $u = \mu_{f,
v}^{[\mu]}(f)(v)$ for some $v \in V$ whose Krylov minimal polynomial has $\mu$ as a root. -/
theorem hasEigenvector_iff_exists_aeval_diffQuot_krylovMinpoly (f : End K V) (μ : K) (u : V) :
    f.HasEigenvector μ u ↔
      ∃ v : V, (krylovMinpoly f v).IsRoot μ ∧
        aeval f (diffQuot (krylovMinpoly f v) μ) v = u := by
  refine ⟨fun ⟨hu_eig, hu_ne⟩ ↦ ?_, ?_⟩
  · refine ⟨u, ?_, ?_⟩
    · rw [(krylovMinpoly_eq_X_sub_C_iff f u μ).mpr ⟨hu_eig, hu_ne⟩]
      simp [IsRoot]
    · rw [(krylovMinpoly_eq_X_sub_C_iff f u μ).mpr ⟨hu_eig, hu_ne⟩, diffQuot_X_sub_C, map_one,
        one_apply_eq_self]
  · rintro ⟨v, hroot, rfl⟩
    exact ⟨apply_aeval_diffQuot_krylovMinpoly_mem_eigenspace f hroot,
      aeval_diffQuot_krylovMinpoly_ne_zero f hroot⟩

/-- Nonzero-vector characterization of $E_\mu(f)$: for any $u \neq 0$, $u \in E_\mu(f)$ if and
only if $u = \mu_{f, v}^{[\mu]}(f)(v)$ for some $v \in V$ with $\mu_{f, v}(\mu) = 0$. -/
theorem mem_eigenspace_iff_exists_aeval_diffQuot_krylovMinpoly (f : End K V) (μ : K) {u : V}
    (hu : u ≠ 0) :
    u ∈ f.eigenspace μ ↔
      ∃ v : V, (krylovMinpoly f v).IsRoot μ ∧
        aeval f (diffQuot (krylovMinpoly f v) μ) v = u := by
  rw [← hasEigenvector_iff_exists_aeval_diffQuot_krylovMinpoly f μ u, hasEigenvector_iff,
    and_iff_left hu]

/-- Full pointwise membership characterization of $E_\mu(f)$: $u \in E_\mu(f)$ if and only if
$u = 0$ or $u = \mu_{f, v}^{[\mu]}(f)(v)$ for some $v \in V$ with $\mu_{f, v}(\mu) = 0$. -/
theorem mem_eigenspace_iff_eq_zero_or_exists_aeval_diffQuot_krylovMinpoly (f : End K V) (μ : K)
    (u : V) :
    u ∈ f.eigenspace μ ↔
      u = 0 ∨
        ∃ v : V, (krylovMinpoly f v).IsRoot μ ∧
          aeval f (diffQuot (krylovMinpoly f v) μ) v = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [mem_eigenspace_iff_exists_aeval_diffQuot_krylovMinpoly f μ hu]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hu⟩

/-- Subspace span characterization of $E_\mu(f)$: the $\mu$-eigenspace equals the $K$-linear
span of $\{\mu_{f, v}^{[\mu]}(f)(v) \mid v \in V,\, \mu_{f, v}(\mu) = 0\}$. -/
theorem eigenspace_eq_span_aeval_diffQuot_krylovMinpoly (f : End K V) (μ : K) :
    f.eigenspace μ =
      Submodule.span K
        {u : V | ∃ v : V, (krylovMinpoly f v).IsRoot μ ∧
          aeval f (diffQuot (krylovMinpoly f v) μ) v = u} := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases eq_or_ne u 0 with rfl | hu_ne
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span
        ((mem_eigenspace_iff_exists_aeval_diffQuot_krylovMinpoly f μ hu_ne).mp hu)
  · rintro u ⟨v, hroot, rfl⟩
    exact apply_aeval_diffQuot_krylovMinpoly_mem_eigenspace f hroot

/-- The dual map of the spectral projection $\pi_{f, \mu}$ equals $P_{f, \mu}(f^*)$. -/
theorem dualMap_genEigenspaceProj (f : End K V) (μ : K) :
    (genEigenspaceProj f μ).dualMap = aeval f.dualMap (genEigenspaceProjPoly f μ) := by
  rw [genEigenspaceProj_def, dualMap_aeval]

/-- The range of the complementary spectral projection $\mathrm{id}_V - \pi_{f, \mu}$ equals
the kernel of $\pi_{f, \mu}$. -/
theorem range_one_sub_genEigenspaceProj (f : End K V) (μ : K) :
    LinearMap.range (1 - genEigenspaceProj f μ) = LinearMap.ker (genEigenspaceProj f μ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_sub]
    have hsq : genEigenspaceProj f μ (genEigenspaceProj f μ x) = genEigenspaceProj f μ x :=
      LinearMap.congr_fun (isIdempotentElem_genEigenspaceProj f μ).eq x
    rw [hsq, sub_self]
  · intro x hx
    refine ⟨x, ?_⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.mem_ker.mp hx, sub_zero]

/-- On the algebraic dual space $V^*$, $\ker(\mathrm{id}_{V^*} - \pi_{f, \mu}^*)$ equals the
maximal generalized $\mu$-eigenspace $E_\mu^\infty(f^*)$. -/
theorem ker_one_sub_dualMap_genEigenspaceProj (f : End K V) (μ : K) :
    LinearMap.ker (1 - (genEigenspaceProj f μ).dualMap) = maxGenEigenspace f.dualMap μ := by
  have hdual_sub : (1 - genEigenspaceProj f μ).dualMap =
      1 - (genEigenspaceProj f μ).dualMap := by
    ext φ x
    simp
  rw [← hdual_sub, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    range_one_sub_genEigenspaceProj f μ, ker_genEigenspaceProj f μ,
    ← maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top]

end SpectralProjector

/-! ### Inner-product adjoint kernel identities -/

section InnerProductAdjoint

variable {𝔽 E : Type*} [RCLike 𝔽] [NormedAddCommGroup E] [InnerProductSpace 𝔽 E]
  [FiniteDimensional 𝔽 E]

/-- Adjoint of a power of a shifted endomorphism:
$((f - \mu \cdot \mathrm{id}_E)^k)^* = (f^* - \overline{\mu} \cdot \mathrm{id}_E)^k$. -/
theorem adjoint_sub_smul_one_pow (f : End 𝔽 E) (μ : 𝔽) (k : ℕ) :
    ((f - μ • (1 : End 𝔽 E)) ^ k).adjoint =
      (f.adjoint - star μ • (1 : End 𝔽 E)) ^ k := by
  simp_rw [← LinearMap.star_eq_adjoint, star_pow, star_sub, star_smul, star_one]

/-- Orthogonal complement of the range of $(f - \mu \cdot \mathrm{id}_E)^k$:
$\mathrm{im}((f - \mu \cdot \mathrm{id}_E)^k)^\perp =
\ker((f^* - \overline{\mu} \cdot \mathrm{id}_E)^k)$. -/
theorem orthogonal_range_sub_smul_pow (f : End 𝔽 E) (μ : 𝔽) (k : ℕ) :
    (LinearMap.range ((f - μ • (1 : End 𝔽 E)) ^ k))ᗮ =
      LinearMap.ker ((f.adjoint - star μ • (1 : End 𝔽 E)) ^ k) := by
  rw [LinearMap.orthogonal_range, adjoint_sub_smul_one_pow]

/-- Over a finite-dimensional inner product space $E$ over `ℝ` or `ℂ`, the fixed-point subspace
$\ker(\mathrm{id}_E - \pi_{f, \mu}^*)$ of the Hilbert adjoint of the spectral projector equals
$\ker((f^* - \overline{\mu} \cdot \mathrm{id}_E)^{\dim E})$. -/
theorem ker_one_sub_adjoint_genEigenspaceProj (f : End 𝔽 E) (μ : 𝔽) :
    LinearMap.ker (1 - (genEigenspaceProj f μ).adjoint) =
      LinearMap.ker ((f.adjoint - star μ • (1 : End 𝔽 E)) ^ Module.finrank 𝔽 E) := by
  have hadj : 1 - (genEigenspaceProj f μ).adjoint = (1 - genEigenspaceProj f μ).adjoint := by
    simp_rw [← LinearMap.star_eq_adjoint, star_sub, star_one]
  rw [hadj, ← LinearMap.orthogonal_range, range_one_sub_genEigenspaceProj f μ,
    ker_genEigenspaceProj f μ, genEigenrange_top_eq_genEigenrange_finrank f μ, genEigenrange_nat,
    orthogonal_range_sub_smul_pow]

/-- Over a finite-dimensional inner product space $E$ over `ℝ` or `ℂ`, the fixed-point subspace
$\ker(\mathrm{id}_E - \pi_{f, \mu}^*)$ of the Hilbert adjoint of the spectral projector equals
the maximal generalized $\overline{\mu}$-eigenspace $E_{\overline{\mu}}^\infty(f^*)$. -/
theorem ker_one_sub_adjoint_genEigenspaceProj_eq_maxGenEigenspace (f : End 𝔽 E) (μ : 𝔽) :
    LinearMap.ker (1 - (genEigenspaceProj f μ).adjoint) =
      maxGenEigenspace f.adjoint (star μ) := by
  rw [ker_one_sub_adjoint_genEigenspaceProj, ← genEigenspace_nat,
    ← maxGenEigenspace_eq_genEigenspace_finrank f.adjoint (star μ)]

end InnerProductAdjoint

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/- Non-vacuity and sharpness witness (a) on `ℚ × ℚ`: for the cyclic nilpotent shear
`jordanShear ℚ`, `π_{J, 0} = 1`, `π_{J, 1} = 0`, the cyclic vector `(0, 1)` has
`μ_{J, (0, 1)} = X ^ 2`, `π_{J, 0} (0, 1) ≠ 0`, and the difference quotient produces the
`0`-eigenvector `(1, 0) ∈ E_0(J)`, while `(0, 1) ∉ E_0(J)` separates `E_0(J)` from `E_0^∞(J)`. -/
example :
    let J : End ℚ (ℚ × ℚ) := jordanShear ℚ
    genEigenspaceProj J 0 = 1 ∧
      genEigenspaceProj J 1 = 0 ∧
      krylovMinpoly J (0, 1) = X ^ 2 ∧
      genEigenspaceProj J 0 (0, 1) ≠ 0 ∧
      aeval J (diffQuot (krylovMinpoly J (0, 1)) 0) (0, 1) = (1, 0) ∧
      (1, 0) ∈ J.eigenspace 0 ∧
      (0, 1) ∉ J.eigenspace 0 := by
  dsimp only
  set J : End ℚ (ℚ × ℚ) := jordanShear ℚ
  have hmax : J.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    simp [J, jordanShear_sq]
  have hproj0 : genEigenspaceProj J 0 = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    exact genEigenspaceProj_apply_of_mem_maxGenEigenspace (hmax ▸ Submodule.mem_top)
  have hproj1 : genEigenspaceProj J 1 = 0 := by
    rw [genEigenspaceProj_eq_zero_iff, minpoly_jordanShear]
    simp [IsRoot]
  have hmin_cyc : krylovMinpoly J (0, 1) = X ^ 2 := by
    have hdvd : krylovMinpoly J (0, 1) ∣ X ^ 2 := by
      rw [← minpoly_jordanShear ℚ]
      exact krylovMinpoly_dvd_minpoly J (0, 1)
    have hdeg : (krylovMinpoly J (0, 1)).natDegree = 2 := by
      rw [natDegree_krylovMinpoly_eq_finrank, (isCyclicVector_jordanShear ℚ).krylovSubmodule_eq_top,
        finrank_top, Module.finrank_prod, Module.finrank_self]
    symm
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (krylovMinpoly_monic J (0, 1)) (monic_X_pow 2) hdvd (by simp [hdeg])
  have hne : genEigenspaceProj J 0 (0, 1) ≠ 0 := by
    rw [hproj0, one_apply_eq_self]
    decide
  have heval : aeval J (diffQuot (krylovMinpoly J (0, 1)) 0) (0, 1) = (1, 0) := by
    rw [hmin_cyc, diffQuot_X_pow 2 0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, pow_one, zero_pow (by decide : 1 ≠ 0), map_zero, zero_mul, Nat.sub_self,
      pow_zero, map_one, one_mul, aeval_X]
    simp [J]
  have heig1 : (1, 0) ∈ J.eigenspace 0 := by
    rw [mem_eigenspace_iff, zero_smul]
    simp [J]
  have hneig : (0, 1) ∉ J.eigenspace 0 := by
    rw [mem_eigenspace_iff, zero_smul]
    intro h
    have h1 : (1 : ℚ) = 0 := by simpa [J] using congrArg Prod.fst h
    exact one_ne_zero h1
  exact ⟨hproj0, hproj1, hmin_cyc, hne, heval, heig1, hneig⟩

/- Non-vacuity and sharpness witness (b) on `ℚ × ℚ`: for the non-cyclic homothety
`f = 2 • 1` and the `f`-invariant line `W = ℚ × {0}`, `π_{f, 2} = 1`, `π_{f, 0} = 0`,
`c_f(W, (1, 0)) = 1`, and `c_f(W, (0, 1)) = X - C 2`. -/
example :
    let f : End ℚ (ℚ × ℚ) := (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))
    let W : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
    ∃ hW : W ∈ f.invtSubmodule,
      genEigenspaceProj f 2 = 1 ∧
      genEigenspaceProj f 0 = 0 ∧
      krylovConductor f hW (1, 0) = 1 ∧
      krylovConductor f hW (0, 1) = X - C 2 := by
  dsimp only
  set f : End ℚ (ℚ × ℚ) := (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))
  set W : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  have hW : W ∈ f.invtSubmodule := by
    rw [mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro _ ⟨a, rfl⟩
    exact ⟨2 * a, by ext <;> simp [f]⟩
  have hmin : minpoly ℚ f = X - C 2 := (two_smul_one_ratProd_witness).1
  have hmax : f.maxGenEigenspace 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp [f]
  have hproj2 : genEigenspaceProj f 2 = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    exact genEigenspaceProj_apply_of_mem_maxGenEigenspace (hmax ▸ Submodule.mem_top)
  have hproj0 : genEigenspaceProj f 0 = 0 := by
    rw [genEigenspaceProj_eq_zero_iff, hmin]
    simp [IsRoot]
  have hcond1 : krylovConductor f hW (1, 0) = 1 := by
    rw [krylovConductor_eq_one_iff]
    exact ⟨1, rfl⟩
  have hcond2 : krylovConductor f hW (0, 1) = X - C 2 := by
    have hdvd : krylovConductor f hW (0, 1) ∣ X - C 2 := by
      simpa [hmin] using krylovConductor_dvd_minpoly f hW (0, 1)
    have hnot : (0, 1) ∉ W := by
      rintro ⟨a, ha⟩
      have h0 : (0 : ℚ) = 1 := congrArg Prod.snd ha
      exact zero_ne_one h0
    have hpos : 0 < (krylovConductor f hW (0, 1)).natDegree :=
      (natDegree_krylovConductor_pos_iff f hW (0, 1)).mpr hnot
    symm
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (krylovConductor_monic f hW (0, 1)) (monic_X_sub_C 2) hdvd ?_
    rw [natDegree_X_sub_C]
    exact hpos
  exact ⟨hW, hproj2, hproj0, hcond1, hcond2⟩

/- The diagonal split operator `(x, y) ↦ (2 * x, 0)` on `ℚ × ℚ`. -/
private def diagTwoZeroRat : End ℚ (ℚ × ℚ) :=
  ((2 : ℚ) • (1 : End ℚ ℚ)).prodMap (0 : End ℚ ℚ)

@[simp]
private theorem diagTwoZeroRat_apply (p : ℚ × ℚ) : diagTwoZeroRat p = (2 * p.1, 0) := by
  simp [diagTwoZeroRat]

/- Proper spectral projector witness on `ℚ × ℚ`: `diagTwoZeroRat` has minimal polynomial
`(X - C 2) * X`, nontrivial proper spectral projection `π_{T, 2} ∉ {0, 1}`,
`π_{T, 2} (1, 1) = (1, 0) ≠ 0` with `2` a root of `μ_{T, (1, 1)}`, `π_{T, 2} (0, 1) = 0` with `2`
not a root of `μ_{T, (0, 1)}`, and difference-quotient eigenvector `(2, 0) ∈ E_2(T)`. -/
example :
    minpoly ℚ diagTwoZeroRat = (X - C 2) * X ∧
      genEigenspaceProj diagTwoZeroRat 2 ≠ 0 ∧
      genEigenspaceProj diagTwoZeroRat 2 ≠ 1 ∧
      genEigenspaceProj diagTwoZeroRat 2 (1, 1) = (1, 0) ∧
      genEigenspaceProj diagTwoZeroRat 2 (0, 1) = 0 ∧
      krylovMinpoly diagTwoZeroRat (1, 1) = (X - C 2) * X ∧
      krylovMinpoly diagTwoZeroRat (0, 1) = X ∧
      aeval diagTwoZeroRat
        (diffQuot (krylovMinpoly diagTwoZeroRat (1, 1)) 2) (1, 1) = (2, 0) ∧
      (2, 0) ∈ diagTwoZeroRat.eigenspace 2 := by
  have hann : aeval diagTwoZeroRat ((X - C (2 : ℚ)) * X) = 0 := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one]
  have hcyc : diagTwoZeroRat.IsCyclicVector (1, 1) := by
    rw [isCyclicVector_iff_span_eq_top, eq_top_iff]
    rintro ⟨a, b⟩ -
    have hlin : (a, b) = b • ((diagTwoZeroRat ^ 0) (1, 1)) +
        ((a - b) / 2) • ((diagTwoZeroRat ^ 1) (1, 1)) := by
      ext <;> simp
    rw [hlin]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hmin : minpoly ℚ diagTwoZeroRat = (X - C 2) * X := by
    have hdvd : minpoly ℚ diagTwoZeroRat ∣ (X - C 2) * X := minpoly.dvd ℚ _ hann
    have hdeg : (minpoly ℚ diagTwoZeroRat).natDegree = 2 := by
      rw [hcyc.natDegree_minpoly_eq_finrank, Module.finrank_prod, Module.finrank_self]
    have hmon : ((X - C 2) * X : ℚ[X]).Monic := (monic_X_sub_C 2).mul monic_X
    have hdeg2 : ((X - C 2) * X : ℚ[X]).natDegree = 2 := by
      rw [(monic_X_sub_C 2).natDegree_mul monic_X, natDegree_X_sub_C, natDegree_X]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (LinearMap.isIntegral diagTwoZeroRat)) hmon hdvd
      (by rw [hdeg, hdeg2])).symm
  have hkry11 : krylovMinpoly diagTwoZeroRat (1, 1) = (X - C 2) * X := by
    have hdvd := krylovMinpoly_dvd_minpoly diagTwoZeroRat (1, 1)
    rw [hmin] at hdvd
    have hdeg : (krylovMinpoly diagTwoZeroRat (1, 1)).natDegree = 2 := by
      rw [(isCyclicVector_iff_natDegree_krylovMinpoly_eq_finrank diagTwoZeroRat (1, 1)).mp hcyc,
        Module.finrank_prod, Module.finrank_self]
    have hmon : ((X - C 2) * X : ℚ[X]).Monic := (monic_X_sub_C 2).mul monic_X
    have hdeg2 : ((X - C 2) * X : ℚ[X]).natDegree = 2 := by
      rw [(monic_X_sub_C 2).natDegree_mul monic_X, natDegree_X_sub_C, natDegree_X]
    symm
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (krylovMinpoly_monic diagTwoZeroRat (1, 1)) hmon hdvd (by rw [hdeg, hdeg2])
  have hkry01 : krylovMinpoly diagTwoZeroRat (0, 1) = X := by
    have heig : (0, 1) ∈ diagTwoZeroRat.eigenspace 0 ∧ ((0, 1) : ℚ × ℚ) ≠ 0 :=
      ⟨by rw [mem_eigenspace_iff]; simp, by decide⟩
    simpa using (krylovMinpoly_eq_X_sub_C_iff diagTwoZeroRat (0, 1) 0).mpr heig
  have h10_max : (1, 0) ∈ diagTwoZeroRat.maxGenEigenspace 2 := by
    rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp
  have h01_range : (0, 1) ∈ diagTwoZeroRat.genEigenrange 2 ⊤ := by
    have hpow : ∀ k : ℕ,
        ((diagTwoZeroRat - (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))) ^ k) (0, 1) =
          ((-2 : ℚ) ^ k) • (0, 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change (diagTwoZeroRat - (2 : ℚ) • (1 : End ℚ (ℚ × ℚ)))
            (((diagTwoZeroRat - (2 : ℚ) • (1 : End ℚ (ℚ × ℚ))) ^ k) (0, 1)) =
          ((-2 : ℚ) ^ (k + 1)) • (0, 1)
        rw [ih, map_smul]
        ext <;> simp; ring
    rw [mem_genEigenrange_top]
    intro k
    refine ⟨((-1 / 2 : ℚ) ^ k) • (0, 1), ?_⟩
    rw [map_smul, hpow, smul_smul, ← mul_pow]
    have hmul : (-1 / 2 : ℚ) * (-2 : ℚ) = 1 := by norm_num
    rw [hmul, one_pow, one_smul]
  have hp10 : genEigenspaceProj diagTwoZeroRat 2 (1, 0) = (1, 0) :=
    genEigenspaceProj_apply_of_mem_maxGenEigenspace h10_max
  have hp01 : genEigenspaceProj diagTwoZeroRat 2 (0, 1) = 0 :=
    genEigenspaceProj_apply_eq_zero_of_mem_genEigenrange_top h01_range
  have hp11 : genEigenspaceProj diagTwoZeroRat 2 (1, 1) = (1, 0) := by
    have hsplit : ((1, 1) : ℚ × ℚ) = (1, 0) + (0, 1) := by ext <;> simp
    rw [hsplit, map_add, hp10, hp01, add_zero]
  have hne0 : genEigenspaceProj diagTwoZeroRat 2 ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 (1, 1)
    rw [hp11, LinearMap.zero_apply] at hval
    exact one_ne_zero (congrArg Prod.fst hval)
  have hne1 : genEigenspaceProj diagTwoZeroRat 2 ≠ 1 := by
    intro h1
    have hval := LinearMap.congr_fun h1 (0, 1)
    rw [hp01, one_apply_eq_self] at hval
    exact zero_ne_one (congrArg Prod.snd hval)
  have heval : aeval diagTwoZeroRat
      (diffQuot (krylovMinpoly diagTwoZeroRat (1, 1)) 2) (1, 1) = (2, 0) := by
    have hq : diffQuot ((X - C (2 : ℚ)) * X) 2 = X := by
      symm
      refine eq_diffQuot_of_mul_eq ?_
      simp
    rw [hkry11, hq, aeval_X]
    simp
  have heig2 : (2, 0) ∈ diagTwoZeroRat.eigenspace 2 := by
    rw [mem_eigenspace_iff]
    ext <;> simp
  exact ⟨hmin, hne0, hne1, hp11, hp01, hkry11, hkry01, heval, heig2⟩

/- Non-normal upper-triangular shear `(x_0, x_1) ↦ (x_0 + x_1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
private def upperShearReal : End ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else 0)
  map_add' x y := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp; ring

@[simp]
private theorem upperShearReal_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    upperShearReal x i = if i = 0 then x 0 + x 1 else 0 := by rfl

/- Non-normal inner-product witness on `EuclideanSpace ℝ (Fin 2)`: `upperShearReal` has
non-self-adjoint oblique spectral projector `π₁ = genEigenspaceProj upperShearReal 1`, and
`ker(1 - π₁*) = ker((f* - 1) ^ dim E)` is a proper nonzero subspace containing `(1, 1)` while
excluding `(0, 1)`. -/
example :
    let π := genEigenspaceProj upperShearReal 1
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 0 else 1)
    π.adjoint ≠ π ∧
      LinearMap.ker (1 - π.adjoint) =
        LinearMap.ker ((upperShearReal.adjoint - star (1 : ℝ) • (1 : End ℝ _)) ^
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      w ∈ LinearMap.ker (1 - π.adjoint) ∧
      w ≠ 0 ∧
      e₁ ∉ LinearMap.ker (1 - π.adjoint) := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 1 else 0)
  set e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then 0 else 1)
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have he₀_max : e₀ ∈ upperShearReal.maxGenEigenspace 1 := by
    rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [e₀]
  have hdiff_range : e₀ - e₁ ∈ upperShearReal.genEigenrange 1 ⊤ := by
    have hpow : ∀ k : ℕ,
        ((upperShearReal - (1 : ℝ) • (1 : End ℝ (EuclideanSpace ℝ (Fin 2)))) ^ k) (e₀ - e₁) =
          ((-1 : ℝ) ^ k) • (e₀ - e₁) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change (upperShearReal - (1 : ℝ) • (1 : End ℝ (EuclideanSpace ℝ (Fin 2))))
            (((upperShearReal - (1 : ℝ) • (1 : End ℝ (EuclideanSpace ℝ (Fin 2)))) ^ k)
              (e₀ - e₁)) =
          ((-1 : ℝ) ^ (k + 1)) • (e₀ - e₁)
        rw [ih, map_smul]
        ext i
        fin_cases i <;> simp [e₀, e₁] <;> ring
    rw [mem_genEigenrange_top]
    intro k
    refine ⟨((-1 : ℝ) ^ k) • (e₀ - e₁), ?_⟩
    rw [map_smul, hpow, smul_smul, ← mul_pow]
    simp
  have hp_e₀ : genEigenspaceProj upperShearReal 1 e₀ = e₀ :=
    genEigenspaceProj_apply_of_mem_maxGenEigenspace he₀_max
  have hp_diff : genEigenspaceProj upperShearReal 1 (e₀ - e₁) = 0 :=
    genEigenspaceProj_apply_eq_zero_of_mem_genEigenrange_top hdiff_range
  have hπ : genEigenspaceProj upperShearReal 1 = upperShearReal := by
    ext x i
    have hdecomp : x = (x 0 + x 1) • e₀ - x 1 • (e₀ - e₁) := by
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have happ : genEigenspaceProj upperShearReal 1 x = (x 0 + x 1) • e₀ := by
      conv_lhs => rw [hdecomp]
      rw [map_sub, map_smul, map_smul, hp_e₀, hp_diff, smul_zero, sub_zero]
    rw [happ]
    fin_cases i <;> simp [e₀]
  have hnot_sa :
      (genEigenspaceProj upperShearReal 1).adjoint ≠ genEigenspaceProj upperShearReal 1 := by
    intro hsa
    have h0 : inner ℝ e₁ (genEigenspaceProj upperShearReal 1 e₀) = 0 := by
      rw [hπ]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, upperShearReal_apply, e₀, e₁]
      norm_num
    have h1 : inner ℝ e₁ ((genEigenspaceProj upperShearReal 1).adjoint e₀) = 1 := by
      rw [LinearMap.adjoint_inner_right, hπ]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, upperShearReal_apply, e₀, e₁]
      norm_num
    rw [hsa, h0] at h1
    exact zero_ne_one h1
  have hker_eq := ker_one_sub_adjoint_genEigenspaceProj upperShearReal 1
  have hw_ker : w ∈ LinearMap.ker (1 - (genEigenspaceProj upperShearReal 1).adjoint) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    symm
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_left, hπ]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, upperShearReal_apply, w]
    norm_num
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw0
    simp [w] at h0
  have he₁_not : e₁ ∉ LinearMap.ker (1 - (genEigenspaceProj upperShearReal 1).adjoint) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    intro heq
    have h0 : inner ℝ ((genEigenspaceProj upperShearReal 1).adjoint e₁) e₁ = 0 := by
      rw [LinearMap.adjoint_inner_left, hπ]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, upperShearReal_apply, e₁]
      norm_num
    have h1 : inner ℝ e₁ e₁ = 1 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, e₁]
      norm_num
    rw [← heq, h1] at h0
    exact one_ne_zero h0
  exact ⟨hnot_sa, hker_eq, hw_ker, hw_ne, he₁_not⟩

end Witnesses

end PaperLib.Module.End
