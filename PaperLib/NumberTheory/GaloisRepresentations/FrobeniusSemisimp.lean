module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Frobenius Semisimplification of Frobenius-Monodromy Pairs

For Weil-Deligne representations attached to `ℓ`-adic Galois representations of local fields, a
Frobenius lift `Φ` and tame monodromy `N` satisfy `Φ ∘ N = q • (N ∘ Φ)`. Compatibility with the
Local Langlands Correspondence requires *Frobenius semisimplification* `(Φ, N)^{F-ss} = (Φ^{ss}, N)`
rather than naive semisimplification `(Φ^{ss}, 0)`, following P. Deligne (1973), *Les constantes
des équations fonctionnelles des fonctions L*, Lecture Notes in Mathematics 349, Section 8.4,
M. Harris and R. Taylor (2001), *The geometry and cohomology of some simple Shimura varieties*,
Annals of Mathematics Studies 151, Chapter I, and A. Caraiani (2012), *Local-global compatibility
and the action of monodromy on nearby cycles*, Duke Mathematical Journal 161, 2311-2413,
Section 2.1.

## Main declarations

* `pow_sub_algebraMap_comp_monodromy`, `pow_sub_smul_one_comp_monodromy`,
  `ker_pow_sub_map_monodromy`, `genEigenspace_map_monodromy`: operator shift identity and
  generalized-eigenspace shift under `Φ ∘ N = q • (N ∘ Φ)`.
* `JordanFrobeniusPair`, `JordanFrobeniusPair.frobSS_monodromy_comm`, and
  `JordanFrobeniusPair.frobUnip_monodromy_comm`: Deligne's Lemma 8.4 via Bézout coprimality.
* `JordanFrobeniusPair.frobSemisimp`, `JordanFrobeniusPair.naiveSemisimp`, and `WDPairEquiv`:
  Frobenius versus naive semisimplification and functorial equivalences.
* `frobDiagPart`, `unipPart`, `TriangularFrobWD`, concrete shear/Steinberg ground producers, and
  sharpness counterexamples (`naive_semisimp_loses_steinberg_monodromy`,
  `non_commuting_split_fails_monodromy_law`, `non_commuting_nilpotent_split_fails_monodromy_law`).

## Source correspondence

* `\label{thm:frob-ss-operator-shift}`, `\label{cor:frob-ss-geneigenspace-shift}`,
  `\label{lem:frob-ss-bezout-disjoint}`: Section 1.
* `\label{def:frob-ss-jordan-pair}`, `\label{lem:frob-ss-bezout-proj}`,
  `\label{thm:frob-ss-deligne-lemma}`, `\label{thm:frob-ss-uniqueness}`: Section 2.
* `\label{def:frob-ss-operations}`, `\label{thm:frob-ss-functoriality}`: Section 3.
* `\label{def:frob-ss-triangular}`, `\label{prop:frob-ss-matrix-nilpotent}`,
  `\label{thm:frob-ss-triangular-invariants}`: Section 4.
* `\label{ex:frob-ss-shear-producer}`, `\label{ex:frob-ss-steinberg-producer}`,
  `\label{thm:frob-ss-naive-counterexample}`, `\label{thm:frob-ss-noncomm-counterexample}`:
  Sections 5 and 6.
-/

@[expose] public section

namespace GaloisRepresentations.FrobeniusSemisimp

/-! ### Section 1: Generalized Eigenspace Shifting and Bézout Kernel Disjointness -/

section ShiftCalculus

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Single-step intertwining shift: if `Φ ∘ N = q • (N ∘ Φ)`, then subtracting the scalar
endomorphism `q * μ` on the left intertwines `N` with `q` times subtracting `μ` on the right. -/
theorem sub_algebraMap_comp_monodromy {Φ N : M →ₗ[R] M} {q : R}
    (hcomm : Φ.comp N = q • (N.comp Φ)) (μ : R) :
    (Φ - algebraMap R (M →ₗ[R] M) (q * μ)).comp N =
      q • (N.comp (Φ - algebraMap R (M →ₗ[R] M) μ)) := by
  ext v
  have h1 : (Φ.comp N) v = (q • (N.comp Φ)) v := congrArg (fun f : M →ₗ[R] M ↦ f v) hcomm
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Algebra.algebraMap_eq_smul_one, one_apply_eq_self, map_sub, map_smul, smul_sub] at h1 ⊢
  rw [h1, mul_smul]

/-- Fundamental operator shift identity for Frobenius-monodromy pairs: whenever
`Φ ∘ N = q • (N ∘ Φ)`, every scalar `μ` and exponent `m : ℕ` satisfy
`((Φ - algebraMap R (M →ₗ[R] M) (q * μ)) ^ m) ∘ N = q ^ m • (N ∘ (Φ - algebraMap R _ μ) ^ m)`. -/
theorem pow_sub_algebraMap_comp_monodromy {Φ N : M →ₗ[R] M} {q : R}
    (hcomm : Φ.comp N = q • (N.comp Φ)) (μ : R) (m : ℕ) :
    ((Φ - algebraMap R (M →ₗ[R] M) (q * μ)) ^ m).comp N =
      (q ^ m) • (N.comp ((Φ - algebraMap R (M →ₗ[R] M) μ) ^ m)) := by
  induction m with
  | zero =>
    ext v
    simp only [pow_zero, LinearMap.comp_apply, one_apply_eq_self, one_smul]
  | succ m ih =>
    ext v
    have hstep := congrArg (fun f : M →ₗ[R] M ↦ f (((Φ - algebraMap R (M →ₗ[R] M) μ) ^ m) v))
      (sub_algebraMap_comp_monodromy hcomm μ)
    have hih := congrArg (fun f : M →ₗ[R] M ↦ f v) ih
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hstep hih ⊢
    rw [pow_succ', pow_succ', pow_succ']
    simp only [mul_apply_eq_comp]
    rw [hih, map_smul, hstep, smul_smul, mul_comm]

/-- Scalar-multiple-of-identity form of `pow_sub_algebraMap_comp_monodromy`. -/
theorem pow_sub_smul_one_comp_monodromy {Φ N : M →ₗ[R] M} {q : R}
    (hcomm : Φ.comp N = q • (N.comp Φ)) (μ : R) (m : ℕ) :
    ((Φ - (q * μ) • (1 : M →ₗ[R] M)) ^ m).comp N =
      (q ^ m) • (N.comp ((Φ - μ • (1 : M →ₗ[R] M)) ^ m)) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using pow_sub_algebraMap_comp_monodromy hcomm μ m

/-- Kernel-level generalized eigenspace shift: if `v` lies in `ker ((Φ - μ • 1) ^ m)`, then `N v`
lies in `ker ((Φ - (q * μ) • 1) ^ m)`. -/
theorem ker_pow_sub_map_monodromy {Φ N : M →ₗ[R] M} {q μ : R} {m : ℕ}
    (hcomm : Φ.comp N = q • (N.comp Φ)) {v : M}
    (hv : v ∈ LinearMap.ker ((Φ - μ • (1 : M →ₗ[R] M)) ^ m)) :
    N v ∈ LinearMap.ker ((Φ - (q * μ) • (1 : M →ₗ[R] M)) ^ m) := by
  rw [LinearMap.mem_ker] at hv ⊢
  have hshift := congrArg (fun f : M →ₗ[R] M ↦ f v) (pow_sub_smul_one_comp_monodromy hcomm μ m)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hshift
  rw [hshift, hv, map_zero, smul_zero]

/-- Under `Φ ∘ N = q • (N ∘ Φ)`, the monodromy operator `N` carries `Φ.genEigenspace μ m` into
`Φ.genEigenspace (q * μ) m` for every `m : ℕ∞`. -/
theorem genEigenspace_map_monodromy {Φ N : Module.End R M} {q μ : R} {m : ℕ∞}
    (hcomm : Φ.comp N = q • (N.comp Φ)) {v : M}
    (hv : v ∈ Φ.genEigenspace μ m) :
    N v ∈ Φ.genEigenspace (q * μ) m := by
  rw [Module.End.mem_genEigenspace] at hv ⊢
  rcases hv with ⟨l, hlm, hker⟩
  exact ⟨l, hlm, ker_pow_sub_map_monodromy hcomm hker⟩

/-- Powers of linear factors `(X - C μ) ^ m` and `(X - C ν) ^ r` are coprime in `R[X]` whenever
`μ - ν` is a unit in `R`. -/
theorem isCoprime_pow_X_sub_C_of_isUnit_sub {μ ν : R} (hunit : IsUnit (μ - ν)) (m r : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C μ) ^ m) ((Polynomial.X - Polynomial.C ν) ^ r) :=
  (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow

private lemma aeval_pow_X_sub_C (Φ : M →ₗ[R] M) (μ : R) (m : ℕ) :
    Polynomial.aeval Φ ((Polynomial.X - Polynomial.C μ) ^ m) =
      (Φ - algebraMap R (M →ₗ[R] M) μ) ^ m := by
  simp [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]

/-- Bézout kernel disjointness: if `μ - ν` is a unit in `R`, any vector annihilated by both
`(Φ - μ) ^ m` and `(Φ - ν) ^ r` vanishes. -/
theorem eq_zero_of_pow_sub_eq_zero_of_isUnit_sub {Φ : M →ₗ[R] M} {μ ν : R}
    (hunit : IsUnit (μ - ν)) {m r : ℕ} {v : M}
    (hμ : ((Φ - algebraMap R (M →ₗ[R] M) μ) ^ m) v = 0)
    (hν : ((Φ - algebraMap R (M →ₗ[R] M) ν) ^ r) v = 0) :
    v = 0 := by
  rcases isCoprime_pow_X_sub_C_of_isUnit_sub hunit m r with ⟨a, b, hab⟩
  have heval := congrArg (fun p : Polynomial R ↦ (Polynomial.aeval Φ p) v) hab
  simp only [map_add, map_mul, map_one, aeval_pow_X_sub_C, LinearMap.add_apply,
    mul_apply_eq_comp, one_apply_eq_self, hμ, hν, map_zero, add_zero] at heval
  exact heval.symm

end ShiftCalculus

section FieldKernelDisjoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field `K`, generalized kernels of `(Φ - μ) ^ m` and `(Φ - ν) ^ r` for distinct scalars
`μ ≠ ν` are disjoint submodules. -/
theorem disjoint_ker_pow_sub_of_ne (Φ : V →ₗ[K] V) {μ ν : K} (hne : μ ≠ ν) (m r : ℕ) :
    Disjoint (LinearMap.ker ((Φ - algebraMap K (V →ₗ[K] V) μ) ^ m))
      (LinearMap.ker ((Φ - algebraMap K (V →ₗ[K] V) ν) ^ r)) := by
  rw [Submodule.disjoint_def]
  exact fun _ hvμ hvν ↦ eq_zero_of_pow_sub_eq_zero_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    hvμ hvν

end FieldKernelDisjoint

/-! ### Section 2: Jordan-Frobenius Pairs and Deligne's Generalized-Eigenspace Theorem -/

/-- A Jordan-Frobenius pair over a field `K` on a `K`-vector space `V`: a Frobenius endomorphism
`frob`, its commuting semisimple and nilpotent Jordan components `frobSS` and `frobUnip`, a
nilpotent monodromy operator `monodromy`, a Frobenius norm scalar `normScalar`, and the finite
system of mutually orthogonal generalized-eigenspace projectors `eigProj` indexed by
`specSupport : Finset K` of nilpotency exponent `nilpBound`. -/
structure JordanFrobeniusPair (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The full Frobenius endomorphism `Φ` acting on `V`. -/
  frob : V →ₗ[K] V
  /-- The commuting semisimple Jordan component `Φ^{ss}` of `frob`. -/
  frobSS : V →ₗ[K] V
  /-- The commuting nilpotent Jordan component `Φ^{u}` of `frob`. -/
  frobUnip : V →ₗ[K] V
  /-- The nilpotent monodromy endomorphism `N` acting on `V`. -/
  monodromy : V →ₗ[K] V
  /-- The Frobenius norm scalar `q : K` in the intertwining relation `Φ ∘ N = q • (N ∘ Φ)`. -/
  normScalar : K
  /-- Finite set of generalized eigenvalues supporting the spectral projectors of `frob`. -/
  specSupport : Finset K
  /-- Generalized-eigenspace projector family indexed by `K` and supported on `specSupport`. -/
  eigProj : K → (V →ₗ[K] V)
  /-- Uniform nilpotency exponent of `frob - μ` on the image of each projector `eigProj μ`. -/
  nilpBound : ℕ
  /-- Additive Jordan decomposition `frob = frobSS + frobUnip`. -/
  frob_eq_add : frob = frobSS + frobUnip
  /-- Commutativity of the semisimple and nilpotent Frobenius components. -/
  commute_ss_unip : Commute frobSS frobUnip
  /-- Nilpotency of the unipotent Frobenius component `frobUnip`. -/
  isNilpotent_unip : IsNilpotent frobUnip
  /-- Nilpotency of the monodromy operator `monodromy`. -/
  isNilpotent_monodromy : IsNilpotent monodromy
  /-- Weil-Deligne intertwining identity `frob ∘ monodromy = normScalar • (monodromy ∘ frob)`. -/
  frob_monodromy_comm : frob.comp monodromy = normScalar • (monodromy.comp frob)
  /-- Completeness of the spectral projectors `∑ μ ∈ specSupport, eigProj μ = 1`. -/
  sum_eigProj : ∑ μ ∈ specSupport, eigProj μ = 1
  /-- Idempotence of each spectral projector on `specSupport`. -/
  eigProj_idem : ∀ μ ∈ specSupport, (eigProj μ).comp (eigProj μ) = eigProj μ
  /-- Mutual orthogonality of distinct spectral projectors on `specSupport`. -/
  eigProj_orthog :
    ∀ μ ∈ specSupport, ∀ ν ∈ specSupport, μ ≠ ν → (eigProj μ).comp (eigProj ν) = 0
  /-- Vanishing of `eigProj μ` outside the finite spectral support `specSupport`. -/
  eigProj_zero_of_notMem : ∀ μ, μ ∉ specSupport → eigProj μ = 0
  /-- Spectral expansion `frobSS = ∑ μ ∈ specSupport, μ • eigProj μ`. -/
  frobSS_eq_sum : frobSS = ∑ μ ∈ specSupport, μ • eigProj μ
  /-- Uniform generalized-eigenspace annihilation `((frob - μ) ^ nilpBound) ∘ eigProj μ = 0`. -/
  genEigen_proj_pow_zero :
    ∀ μ ∈ specSupport,
      ((frob - algebraMap K (V →ₗ[K] V) μ) ^ nilpBound).comp (eigProj μ) = 0

section JordanFrobeniusTheory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Extensionality of `JordanFrobeniusPair` across its operator, scalar, and grading components. -/
theorem JordanFrobeniusPair.ext {P₁ P₂ : JordanFrobeniusPair K V}
    (hfrob : P₁.frob = P₂.frob) (hss : P₁.frobSS = P₂.frobSS)
    (hunip : P₁.frobUnip = P₂.frobUnip) (hmon : P₁.monodromy = P₂.monodromy)
    (hnorm : P₁.normScalar = P₂.normScalar) (hsupp : P₁.specSupport = P₂.specSupport)
    (hproj : P₁.eigProj = P₂.eigProj) (hbnd : P₁.nilpBound = P₂.nilpBound) :
    P₁ = P₂ := by
  cases P₁
  cases P₂
  subst hfrob hss hunip hmon hnorm hsupp hproj hbnd
  rfl

/-- Distinct scalars `μ ≠ ν` in `K` have orthogonal projectors
`(P.eigProj μ) ∘ (P.eigProj ν) = 0`. -/
theorem JordanFrobeniusPair.eigProj_comp_of_ne (P : JordanFrobeniusPair K V) {μ ν : K}
    (hne : μ ≠ ν) :
    (P.eigProj μ).comp (P.eigProj ν) = 0 := by
  by_cases hμ : μ ∈ P.specSupport
  · by_cases hν : ν ∈ P.specSupport
    · exact P.eigProj_orthog μ hμ ν hν hne
    · rw [P.eigProj_zero_of_notMem ν hν, LinearMap.comp_zero]
  · rw [P.eigProj_zero_of_notMem μ hμ, LinearMap.zero_comp]

/-- Pointwise decomposition `∑ μ ∈ P.specSupport, P.eigProj μ v = v` of every vector `v : V`. -/
theorem JordanFrobeniusPair.sum_eigProj_apply (P : JordanFrobeniusPair K V) (v : V) :
    ∑ μ ∈ P.specSupport, P.eigProj μ v = v := by
  simpa only [LinearMap.sum_apply, one_apply_eq_self] using
    congrArg (fun f : V →ₗ[K] V ↦ f v) P.sum_eigProj

/-- For every `μ : K`, `P.frobSS ∘ P.eigProj μ = μ • P.eigProj μ`. -/
theorem JordanFrobeniusPair.frobSS_comp_eigProj (P : JordanFrobeniusPair K V) (μ : K) :
    P.frobSS.comp (P.eigProj μ) = μ • P.eigProj μ := by
  ext v
  by_cases hμ : μ ∈ P.specSupport
  · simp only [P.frobSS_eq_sum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single μ]
    · simpa only [LinearMap.comp_apply] using
        congrArg (fun x : V ↦ μ • x) (congrArg (fun f : V →ₗ[K] V ↦ f v) (P.eigProj_idem μ hμ))
    · intro ν hν hνμ
      have horth := congrArg (fun f : V →ₗ[K] V ↦ f v) (P.eigProj_orthog ν hν μ hμ hνμ)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at horth
      rw [horth, smul_zero]
    · exact fun hnot ↦ False.elim (hnot hμ)
  · rw [P.eigProj_zero_of_notMem μ hμ, LinearMap.comp_zero, smul_zero]

/-- Pointwise eigenvalue action `P.frobSS (P.eigProj μ v) = μ • P.eigProj μ v`. -/
theorem JordanFrobeniusPair.frobSS_eigProj_apply (P : JordanFrobeniusPair K V) (μ : K) (v : V) :
    P.frobSS (P.eigProj μ v) = μ • P.eigProj μ v := by
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using
    congrArg (fun f : V →ₗ[K] V ↦ f v) (P.frobSS_comp_eigProj μ)

/-- Uniform annihilation `((P.frob - μ) ^ P.nilpBound) (P.eigProj μ v) = 0` for all `μ : K`. -/
theorem JordanFrobeniusPair.pow_sub_eigProj_apply_eq_zero (P : JordanFrobeniusPair K V)
    (μ : K) (v : V) :
    ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ P.nilpBound) (P.eigProj μ v) = 0 := by
  by_cases hμ : μ ∈ P.specSupport
  · simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : V →ₗ[K] V ↦ f v) (P.genEigen_proj_pow_zero μ hμ)
  · rw [P.eigProj_zero_of_notMem μ hμ, LinearMap.zero_apply, map_zero]

/-- Bézout generalized-eigenspace projection theorem: for every scalar `μ : K` and exponent
`r : ℕ`, if `((P.frob - μ) ^ r) v = 0`, then `P.eigProj μ v = v`. -/
theorem JordanFrobeniusPair.eigProj_apply_eq_self_of_pow_sub_eq_zero
    (P : JordanFrobeniusPair K V) {μ : K} {r : ℕ} {v : V}
    (hv : ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ r) v = 0) :
    P.eigProj μ v = v := by
  classical
  let s : Finset K := P.specSupport.erase μ
  let Q : Polynomial K := ∏ ρ ∈ s, (Polynomial.X - Polynomial.C ρ) ^ P.nilpBound
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C μ) ^ (r + P.nilpBound)) Q :=
    IsCoprime.prod_right fun ρ hρ ↦
      isCoprime_pow_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (Finset.mem_erase.mp hρ).1.symm).isUnit (r + P.nilpBound) P.nilpBound
  let w : V := v - P.eigProj μ v
  have hw_sum : w = ∑ ρ ∈ s, P.eigProj ρ v := by
    by_cases hμ : μ ∈ P.specSupport
    · have hs := P.sum_eigProj_apply v
      rw [← Finset.add_sum_erase _ _ hμ] at hs
      exact sub_eq_of_eq_add' hs.symm
    · have hp0 : P.eigProj μ v = 0 := by rw [P.eigProj_zero_of_notMem μ hμ, LinearMap.zero_apply]
      change v - P.eigProj μ v = ∑ ρ ∈ P.specSupport.erase μ, P.eigProj ρ v
      rw [hp0, sub_zero, Finset.erase_eq_of_notMem hμ]
      exact (P.sum_eigProj_apply v).symm
  have hwQ : (Polynomial.aeval P.frob Q) w = 0 := by
    rw [hw_sum, map_sum]
    refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
    rcases Finset.dvd_prod_of_mem (fun x ↦ (Polynomial.X - Polynomial.C x) ^ P.nilpBound) hρ with
      ⟨R, hR⟩
    have hQeq : Q = (Polynomial.X - Polynomial.C ρ) ^ P.nilpBound * R := hR
    rw [hQeq, mul_comm, map_mul, aeval_pow_X_sub_C, mul_apply_eq_comp,
      P.pow_sub_eigProj_apply_eq_zero ρ v, map_zero]
  have hwP :
      (Polynomial.aeval P.frob ((Polynomial.X - Polynomial.C μ) ^ (r + P.nilpBound))) w = 0 := by
    rw [aeval_pow_X_sub_C, map_sub]
    have hv' : ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ (r + P.nilpBound)) v = 0 := by
      rw [add_comm, pow_add, mul_apply_eq_comp, hv, map_zero]
    have hp' :
        ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ (r + P.nilpBound)) (P.eigProj μ v) = 0 := by
      rw [pow_add, mul_apply_eq_comp, P.pow_sub_eigProj_apply_eq_zero μ v, map_zero]
    rw [hv', hp', sub_self]
  rcases hcop with ⟨a, b, hab⟩
  have hbez := congrArg (fun p : Polynomial K ↦ (Polynomial.aeval P.frob p) w) hab
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
    one_apply_eq_self, hwP, hwQ, map_zero, add_zero] at hbez
  exact (sub_eq_zero.mp hbez.symm).symm

/-- For every scalar `μ : K`, the image of `P.eigProj μ` equals
`Module.End.maxGenEigenspace P.frob μ`. -/
theorem JordanFrobeniusPair.range_eigProj_eq_maxGenEigenspace
    (P : JordanFrobeniusPair K V) (μ : K) :
    LinearMap.range (P.eigProj μ) = Module.End.maxGenEigenspace P.frob μ := by
  ext v
  rw [LinearMap.mem_range, Module.End.mem_maxGenEigenspace]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨P.nilpBound, hx ▸ by
      simpa only [Algebra.algebraMap_eq_smul_one] using P.pow_sub_eigProj_apply_eq_zero μ x⟩,
    fun ⟨_, hr⟩ ↦ ⟨v, P.eigProj_apply_eq_self_of_pow_sub_eq_zero
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hr)⟩⟩

/-- Key spectral collapse lemma: every generalized `μ`-eigenvector of `P.frob` is a genuine
`μ`-eigenvector of the semisimple part `P.frobSS`. -/
theorem JordanFrobeniusPair.frobSS_apply_of_pow_sub_eq_zero
    (P : JordanFrobeniusPair K V) {μ : K} {r : ℕ} {v : V}
    (hv : ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ r) v = 0) :
    P.frobSS v = μ • v := by
  have hproj := P.eigProj_apply_eq_self_of_pow_sub_eq_zero hv
  rw [← hproj, P.frobSS_eigProj_apply, hproj]

/-- **Deligne's Lemma 8.4 (Semisimple Frobenius-Monodromy Compatibility)**: in any
`JordanFrobeniusPair`, the semisimple Frobenius component `frobSS` automatically satisfies the
same norm-scaled monodromy intertwining law `frobSS ∘ monodromy = normScalar • (monodromy ∘ frobSS)`
as `frob`. -/
theorem JordanFrobeniusPair.frobSS_monodromy_comm (P : JordanFrobeniusPair K V) :
    P.frobSS.comp P.monodromy = P.normScalar • (P.monodromy.comp P.frobSS) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [← P.sum_eigProj_apply v, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hshift := congrArg (fun f : V →ₗ[K] V ↦ f (P.eigProj μ v))
    (pow_sub_algebraMap_comp_monodromy P.frob_monodromy_comm μ P.nilpBound)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hshift
  have hann_Nv : ((P.frob - algebraMap K (V →ₗ[K] V) (P.normScalar * μ)) ^ P.nilpBound)
      (P.monodromy (P.eigProj μ v)) = 0 := by
    rw [hshift, P.pow_sub_eigProj_apply_eq_zero μ v, map_zero, smul_zero]
  rw [P.frobSS_apply_of_pow_sub_eq_zero hann_Nv, P.frobSS_eigProj_apply, map_smul, mul_smul]

/-- Companion to Deligne's Lemma 8.4: the nilpotent Frobenius component `frobUnip` also satisfies
`frobUnip ∘ monodromy = normScalar • (monodromy ∘ frobUnip)`. -/
theorem JordanFrobeniusPair.frobUnip_monodromy_comm (P : JordanFrobeniusPair K V) :
    P.frobUnip.comp P.monodromy = P.normScalar • (P.monodromy.comp P.frobUnip) := by
  rw [eq_sub_of_add_eq' P.frob_eq_add.symm, LinearMap.sub_comp, LinearMap.comp_sub, smul_sub,
    P.frob_monodromy_comm, P.frobSS_monodromy_comm]

/-- Spectral projector intertwining under monodromy (Caraiani, Section 2.1): when
`P.normScalar ≠ 0`, `P.eigProj (P.normScalar * μ) ∘ P.monodromy = P.monodromy ∘ P.eigProj μ`
for every `μ : K`. -/
theorem JordanFrobeniusPair.eigProj_comp_monodromy_of_ne_zero (P : JordanFrobeniusPair K V)
    (hq : P.normScalar ≠ 0) (μ : K) :
    (P.eigProj (P.normScalar * μ)).comp P.monodromy = P.monodromy.comp (P.eigProj μ) := by
  classical
  ext v
  simp only [LinearMap.comp_apply]
  have hterm : ∀ ν ∈ P.specSupport,
      P.eigProj (P.normScalar * μ) (P.monodromy (P.eigProj ν v)) =
        if ν = μ then P.monodromy (P.eigProj μ v) else 0 := by
    intro ν _
    have hshift := congrArg (fun f : V →ₗ[K] V ↦ f (P.eigProj ν v))
      (pow_sub_algebraMap_comp_monodromy P.frob_monodromy_comm ν P.nilpBound)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hshift
    have hann_Nv : ((P.frob - algebraMap K (V →ₗ[K] V) (P.normScalar * ν)) ^ P.nilpBound)
        (P.monodromy (P.eigProj ν v)) = 0 := by
      rw [hshift, P.pow_sub_eigProj_apply_eq_zero ν v, map_zero, smul_zero]
    have hfix := P.eigProj_apply_eq_self_of_pow_sub_eq_zero hann_Nv
    split_ifs with hνμ
    · exact hνμ ▸ hfix
    · rw [← hfix]
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
        congrArg (fun f : V →ₗ[K] V ↦ f (P.monodromy (P.eigProj ν v)))
          (P.eigProj_comp_of_ne fun heq ↦ hνμ (mul_left_cancel₀ hq heq).symm)
  conv_lhs => rw [← P.sum_eigProj_apply v, map_sum, map_sum]
  rw [Finset.sum_congr rfl hterm]
  by_cases hμ : μ ∈ P.specSupport
  · simp [hμ]
  · simp [P.eigProj_zero_of_notMem μ hμ]

/-- Uniqueness of the Jordan decomposition: if `P.frob = S + U` with `Commute S U`, `U` nilpotent,
and `S ∘ Q μ = μ • Q μ` across a complete family `Q` on `T : Finset K`, then `S = P.frobSS` and
`U = P.frobUnip`. -/
theorem JordanFrobeniusPair.frobSS_unique (P : JordanFrobeniusPair K V)
    {S U : V →ₗ[K] V} {T : Finset K} {Q : K → (V →ₗ[K] V)}
    (hadd : P.frob = S + U) (hcomm : Commute S U) (hnilp : IsNilpotent U)
    (hQsum : ∑ μ ∈ T, Q μ = 1) (hSQ : ∀ μ ∈ T, S.comp (Q μ) = μ • Q μ) :
    S = P.frobSS ∧ U = P.frobUnip := by
  have hS : S = P.frobSS := by
    rcases hnilp with ⟨r, hr⟩
    ext v
    have hv_sum : v = ∑ μ ∈ T, Q μ v := by
      simpa only [LinearMap.sum_apply, one_apply_eq_self] using
        (congrArg (fun f : V →ₗ[K] V ↦ f v) hQsum).symm
    rw [hv_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hS_qv : S (Q μ v) = μ • Q μ v := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using
        congrArg (fun f : V →ₗ[K] V ↦ f v) (hSQ μ hμ)
    have hstep :
        ∀ k : ℕ, ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ k) (Q μ v) = (U ^ k) (Q μ v) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, hadd]
        have hce := congrArg (fun f : V →ₗ[K] V ↦ f (Q μ v)) (hcomm.pow_right k).eq
        simp only [mul_apply_eq_comp] at hce
        simp only [LinearMap.sub_apply, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, one_apply_eq_self]
        rw [hce, hS_qv, map_smul, add_sub_cancel_left]
    have hann : ((P.frob - algebraMap K (V →ₗ[K] V) μ) ^ r) (Q μ v) = 0 := by
      rw [hstep r, hr, LinearMap.zero_apply]
    rw [hS_qv, P.frobSS_apply_of_pow_sub_eq_zero hann]
  exact ⟨hS, add_left_cancel ((hS ▸ hadd).symm.trans P.frob_eq_add)⟩

end JordanFrobeniusTheory

/-! ### Section 3: Frobenius Semisimplification, Naive Semisimplification, and Functoriality -/

section SemisimplificationAndEquiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Frobenius semisimplification** `(r, N)^{F-ss} = (r^{ss}, N)` of a `JordanFrobeniusPair`
(Deligne, Section 8.4, Harris-Taylor, Chapter I, and Caraiani, Section 2.1): replaces `frob` by
`frobSS` and `frobUnip` by `0` while keeping `monodromy` unchanged, justified by
`JordanFrobeniusPair.frobSS_monodromy_comm`. -/
def JordanFrobeniusPair.frobSemisimp (P : JordanFrobeniusPair K V) :
    JordanFrobeniusPair K V where
  frob := P.frobSS
  frobSS := P.frobSS
  frobUnip := 0
  monodromy := P.monodromy
  normScalar := P.normScalar
  specSupport := P.specSupport
  eigProj := P.eigProj
  nilpBound := 1
  frob_eq_add := (add_zero P.frobSS).symm
  commute_ss_unip := Commute.zero_right P.frobSS
  isNilpotent_unip := IsNilpotent.zero
  isNilpotent_monodromy := P.isNilpotent_monodromy
  frob_monodromy_comm := P.frobSS_monodromy_comm
  sum_eigProj := P.sum_eigProj
  eigProj_idem := P.eigProj_idem
  eigProj_orthog := P.eigProj_orthog
  eigProj_zero_of_notMem := P.eigProj_zero_of_notMem
  frobSS_eq_sum := P.frobSS_eq_sum
  genEigen_proj_pow_zero := fun μ _ ↦ by
    ext v
    simp only [pow_one, LinearMap.comp_apply, LinearMap.sub_apply, P.frobSS_eigProj_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, sub_self,
      LinearMap.zero_apply]

@[scoped simp] theorem JordanFrobeniusPair.frobSemisimp_frob (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.frob = P.frobSS := rfl

@[scoped simp] theorem JordanFrobeniusPair.frobSemisimp_frobSS (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.frobSS = P.frobSS := rfl

@[scoped simp] theorem JordanFrobeniusPair.frobSemisimp_frobUnip (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.frobUnip = 0 := rfl

@[scoped simp] theorem JordanFrobeniusPair.frobSemisimp_monodromy (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.monodromy = P.monodromy := rfl

@[scoped simp] theorem JordanFrobeniusPair.frobSemisimp_normScalar (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.normScalar = P.normScalar := rfl

/-- Frobenius semisimplification is idempotent: `(P^{F-ss})^{F-ss} = P^{F-ss}`. -/
theorem JordanFrobeniusPair.frobSemisimp_idem (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.frobSemisimp = P.frobSemisimp := rfl

/-- Frobenius semisimplification leaves `P.frob` unchanged if and only if `P.frobUnip = 0`. -/
theorem JordanFrobeniusPair.frobSemisimp_frob_eq_self_iff (P : JordanFrobeniusPair K V) :
    P.frobSemisimp.frob = P.frob ↔ P.frobUnip = 0 := by
  rw [frobSemisimp_frob]
  constructor
  · intro h
    have hadd := P.frob_eq_add
    rw [← h] at hadd
    exact add_left_cancel (hadd.symm.trans (add_zero P.frobSS).symm)
  · intro h
    rw [P.frob_eq_add, h, add_zero]

/-- **Naive semisimplification** `(r, N) ↦ (r^{ss}, 0)` of a `JordanFrobeniusPair`, which discards
the nilpotent monodromy operator `monodromy` alongside `frobUnip`. -/
def JordanFrobeniusPair.naiveSemisimp (P : JordanFrobeniusPair K V) : JordanFrobeniusPair K V :=
  { P.frobSemisimp with
    monodromy := 0
    isNilpotent_monodromy := IsNilpotent.zero
    frob_monodromy_comm := by simp only [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero] }

@[scoped simp] theorem JordanFrobeniusPair.naiveSemisimp_frob (P : JordanFrobeniusPair K V) :
    P.naiveSemisimp.frob = P.frobSS := rfl

@[scoped simp] theorem JordanFrobeniusPair.naiveSemisimp_monodromy (P : JordanFrobeniusPair K V) :
    P.naiveSemisimp.monodromy = 0 := rfl

/-- Frobenius semisimplification agrees with naive semisimplification if and only if the monodromy
operator vanishes. -/
theorem JordanFrobeniusPair.frobSemisimp_eq_naiveSemisimp_iff (P : JordanFrobeniusPair K V) :
    P.frobSemisimp = P.naiveSemisimp ↔ P.monodromy = 0 :=
  ⟨fun h ↦ by simpa only [frobSemisimp_monodromy, naiveSemisimp_monodromy] using
      congrArg JordanFrobeniusPair.monodromy h,
    fun h ↦ JordanFrobeniusPair.ext rfl rfl rfl h rfl rfl rfl rfl⟩

end SemisimplificationAndEquiv

/-- An isomorphism of Weil-Deligne / Jordan-Frobenius pairs: a `K`-linear equivalence
`equiv : V₁ ≃ₗ[K] V₂` intertwining both `frob` and `monodromy`. -/
structure WDPairEquiv {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (P₁ : JordanFrobeniusPair K V₁) (P₂ : JordanFrobeniusPair K V₂) where
  /-- Underlying `K`-linear isomorphism of representation spaces. -/
  equiv : V₁ ≃ₗ[K] V₂
  /-- Intertwining of full Frobenius operators `equiv ∘ P₁.frob = P₂.frob ∘ equiv`. -/
  map_frob : equiv.toLinearMap.comp P₁.frob = P₂.frob.comp equiv.toLinearMap
  /-- Intertwining of monodromy operators `equiv ∘ P₁.monodromy = P₂.monodromy ∘ equiv`. -/
  map_monodromy : equiv.toLinearMap.comp P₁.monodromy = P₂.monodromy.comp equiv.toLinearMap

section WDPairEquivTheory

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- Identity isomorphism of any `JordanFrobeniusPair`. -/
def WDPairEquiv.refl (P : JordanFrobeniusPair K V₁) : WDPairEquiv P P where
  equiv := LinearEquiv.refl K V₁
  map_frob := rfl
  map_monodromy := rfl

private lemma WDPairEquiv.map_pow_sub_frob {P₁ : JordanFrobeniusPair K V₁}
    {P₂ : JordanFrobeniusPair K V₂} (e : WDPairEquiv P₁ P₂) (μ : K) (m : ℕ) (v : V₁) :
    e.equiv (((P₁.frob - algebraMap K (V₁ →ₗ[K] V₁) μ) ^ m) v) =
      ((P₂.frob - algebraMap K (V₂ →ₗ[K] V₂) μ) ^ m) (e.equiv v) := by
  induction m generalizing v with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    have hf := congrArg (fun f : V₁ →ₗ[K] V₂ ↦ f (((P₁.frob - algebraMap K _ μ) ^ m) v))
      e.map_frob
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Algebra.algebraMap_eq_smul_one] at hf
    simp only [LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, hf]

/-- Every `WDPairEquiv` automatically intertwines the semisimple components `frobSS`. -/
theorem WDPairEquiv.map_frobSS {P₁ : JordanFrobeniusPair K V₁}
    {P₂ : JordanFrobeniusPair K V₂} (e : WDPairEquiv P₁ P₂) :
    e.equiv.toLinearMap.comp P₁.frobSS = P₂.frobSS.comp e.equiv.toLinearMap := by
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← P₁.sum_eigProj_apply v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hann : ((P₂.frob - algebraMap K (V₂ →ₗ[K] V₂) μ) ^ P₁.nilpBound)
      (e.equiv (P₁.eigProj μ v)) = 0 := by
    rw [← e.map_pow_sub_frob μ P₁.nilpBound (P₁.eigProj μ v),
      P₁.pow_sub_eigProj_apply_eq_zero μ v, map_zero]
  rw [P₁.frobSS_eigProj_apply, map_smul, P₂.frobSS_apply_of_pow_sub_eq_zero hann]

/-- **Functoriality of Frobenius semisimplification**: any isomorphism `e : WDPairEquiv P₁ P₂`
induces an isomorphism `WDPairEquiv P₁.frobSemisimp P₂.frobSemisimp` on the same underlying linear
equivalence. -/
def WDPairEquiv.frobSemisimp {P₁ : JordanFrobeniusPair K V₁}
    {P₂ : JordanFrobeniusPair K V₂} (e : WDPairEquiv P₁ P₂) :
    WDPairEquiv P₁.frobSemisimp P₂.frobSemisimp where
  equiv := e.equiv
  map_frob := e.map_frobSS
  map_monodromy := e.map_monodromy

/-- Vanishing of monodromy is invariant under `WDPairEquiv`. -/
theorem WDPairEquiv.monodromy_eq_zero_iff {P₁ : JordanFrobeniusPair K V₁}
    {P₂ : JordanFrobeniusPair K V₂} (e : WDPairEquiv P₁ P₂) :
    P₁.monodromy = 0 ↔ P₂.monodromy = 0 := by
  constructor
  · intro h1
    ext w
    have hm := congrArg (fun f : V₁ →ₗ[K] V₂ ↦ f (e.equiv.symm w)) e.map_monodromy
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, LinearMap.zero_apply,
      map_zero, LinearEquiv.apply_symm_apply] using hm.symm
  · intro h2
    ext v
    apply e.equiv.injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, h2, LinearMap.zero_apply,
      map_zero] using congrArg (fun f : V₁ →ₗ[K] V₂ ↦ f v) e.map_monodromy

end WDPairEquivTheory

/-! ### Section 4: Upper-Triangular Matrix Frobenius Semisimplification (`TriangularFrobWD`) -/

section UpperTriangularMatrices

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Diagonal semisimple matrix component `frobDiagPart A = Matrix.diagonal (Matrix.diag A)` of a
square `n × n` matrix `A`. -/
def frobDiagPart (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (Matrix.diag A)

/-- Strictly off-diagonal part `unipPart A = A - frobDiagPart A` of a square `n × n` matrix `A`
(strictly upper-triangular and nilpotent whenever `A` is upper-triangular). -/
def unipPart (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A - frobDiagPart A

@[scoped simp] theorem diagPart_apply_self (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    frobDiagPart A i i = A i i := by simp [frobDiagPart]

/-- Off-diagonal entries of `frobDiagPart A` vanish. -/
theorem diagPart_apply_of_ne (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hne : i ≠ j) :
    frobDiagPart A i j = 0 := by simp [frobDiagPart, hne]

@[scoped simp] theorem unipPart_apply_self (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    unipPart A i i = 0 := by simp [unipPart]

/-- Off-diagonal entries of `unipPart A` agree with those of `A`. -/
theorem unipPart_apply_of_ne (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hne : i ≠ j) :
    unipPart A i j = A i j := by simp [unipPart, diagPart_apply_of_ne A hne]

/-- Additive matrix decomposition `frobDiagPart A + unipPart A = A`. -/
theorem diagPart_add_unipPart (A : Matrix (Fin n) (Fin n) R) :
    frobDiagPart A + unipPart A = A :=
  add_sub_cancel (frobDiagPart A) A

/-- Extracting the diagonal part is idempotent: `frobDiagPart (frobDiagPart A) = frobDiagPart A`. -/
@[scoped simp] theorem diagPart_idempotent (A : Matrix (Fin n) (Fin n) R) :
    frobDiagPart (frobDiagPart A) = frobDiagPart A := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · rw [diagPart_apply_of_ne _ h, diagPart_apply_of_ne _ h]

/-- `frobDiagPart A` preserves the trace of `A`. -/
theorem trace_diagPart_eq (A : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (frobDiagPart A) = Matrix.trace A := by
  simp [frobDiagPart, Matrix.trace]

/-- For an upper-triangular matrix `A`, `frobDiagPart A` has the same determinant as `A`. -/
theorem det_diagPart_eq {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    Matrix.det (frobDiagPart A) = Matrix.det A := by
  rw [frobDiagPart, Matrix.det_diagonal, Matrix.det_of_isUpperTriangular hA]
  rfl

/-- For an upper-triangular matrix `A`, `frobDiagPart A` has the same characteristic polynomial as
`A`. -/
theorem charpoly_diagPart_eq {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    Matrix.charpoly (frobDiagPart A) = Matrix.charpoly A := by
  rw [frobDiagPart, Matrix.charpoly_diagonal, Matrix.charpoly_of_isUpperTriangular A hA]
  rfl

/-- `frobDiagPart A` is always upper-triangular. -/
theorem isUpperTriangular_diagPart (A : Matrix (Fin n) (Fin n) R) :
    (frobDiagPart A).IsUpperTriangular :=
  fun _ _ hji ↦ diagPart_apply_of_ne A (ne_of_gt hji)

/-- If `A` is upper-triangular, then `unipPart A` is also upper-triangular. -/
theorem isUpperTriangular_unipPart {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    (unipPart A).IsUpperTriangular := by
  intro i j hji
  have hij : i ≠ j := ne_of_gt hji
  change A i j - frobDiagPart A i j = 0
  rw [hA hji, diagPart_apply_of_ne A hij, sub_zero]

private lemma pow_apply_eq_zero_of_strictUpper {M : Matrix (Fin n) (Fin n) R}
    (htri : M.IsUpperTriangular) (hdiag : ∀ i : Fin n, M i i = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.1 < i.1 + k → (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hji
    rw [Nat.add_zero] at hji
    have hij : i ≠ j := fun h ↦ Nat.ne_of_lt hji (congrArg Fin.val h).symm
    simp [hij]
  | succ k ih =>
    intro i j hji
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : j.1 ≤ l.1
    · rcases eq_or_lt_of_le hlj with h_eq | h_lt
      · rw [Fin.ext h_eq.symm, hdiag j, mul_zero]
      · rw [htri h_lt, mul_zero]
    · rw [ih i l (by omega), zero_mul]

/-- Any upper-triangular `n × n` matrix with zero diagonal satisfies `M ^ n = 0`. -/
theorem pow_eq_zero_of_isUpperTriangular_diag_zero {M : Matrix (Fin n) (Fin n) R}
    (htri : M.IsUpperTriangular) (hdiag : ∀ i : Fin n, M i i = 0) :
    M ^ n = 0 := by
  ext i j
  exact pow_apply_eq_zero_of_strictUpper htri hdiag n i j
    (Nat.lt_of_lt_of_le j.2 (Nat.le_add_left n i.1))

/-- For any upper-triangular `n × n` matrix `A`, `(unipPart A) ^ n = 0`. -/
theorem pow_unipPart_eq_zero {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    unipPart A ^ n = 0 :=
  pow_eq_zero_of_isUpperTriangular_diag_zero (isUpperTriangular_unipPart hA) (unipPart_apply_self A)

/-- For any upper-triangular `n × n` matrix `A`, `unipPart A` is nilpotent. -/
theorem isNilpotent_unipPart {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    IsNilpotent (unipPart A) :=
  ⟨n, pow_unipPart_eq_zero hA⟩

/-- An upper-triangular matrix `A` is invertible if and only if `frobDiagPart A` is invertible. -/
theorem isUnit_frobDiagPart_iff {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) :
    IsUnit (frobDiagPart A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_diagPart_eq hA]

end UpperTriangularMatrices

section MatrixFieldCharacterization

variable {n : ℕ} {K : Type*} [Field K]

/-- Over a field `K`, `frobDiagPart A` commutes with `A` if and only if every nonzero entry
`A i j ≠ 0` occurs within an equal-diagonal block `A i i = A j j`. -/
theorem commute_diagPart_iff (A : Matrix (Fin n) (Fin n) K) :
    Commute (frobDiagPart A) A ↔ ∀ i j : Fin n, A i j ≠ 0 → A i i = A j j := by
  change frobDiagPart A * A = A * frobDiagPart A ↔ _
  constructor
  · intro h i j hij
    have hij_eq := congrFun (congrFun h i) j
    simp only [frobDiagPart, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply] at hij_eq
    have hsub : (A i i - A j j) * A i j = 0 := by
      calc
        (A i i - A j j) * A i j = A i i * A i j - A i j * A j j := by ring
        _ = 0 := sub_eq_zero.mpr hij_eq
    exact (mul_eq_zero.mp hsub).elim sub_eq_zero.mp fun h0 ↦ False.elim (hij h0)
  · intro h
    ext i j
    simp only [frobDiagPart, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply]
    by_cases hij : A i j = 0
    · simp [hij]
    · rw [h i j hij, mul_comm]

/-- Coordinate diagonal projector onto indices `i : Fin n` where `A i i = μ`. -/
noncomputable def diagEigProj (A : Matrix (Fin n) (Fin n) K) (μ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i ↦ @ite K (A i i = μ) (Classical.propDecidable _) 1 0

/-- Each `diagEigProj A μ` is idempotent, and distinct scalars yield orthogonal projectors. -/
theorem diagEigProj_mul (A : Matrix (Fin n) (Fin n) K) (μ ν : K) :
    (diagEigProj A μ * diagEigProj A μ = diagEigProj A μ) ∧
      (μ ≠ ν → diagEigProj A μ * diagEigProj A ν = 0) := by
  refine ⟨?_, fun hne ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hμ : A i i = μ
      · simp [diagEigProj, hμ]
      · simp [diagEigProj, hμ]
    · simp [diagEigProj, hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hμ : A i i = μ
      · simp [diagEigProj, hμ, hne]
      · simp [diagEigProj, hμ]
    · simp [diagEigProj, hij]

end MatrixFieldCharacterization

/-- Explicit `n × n` upper-triangular Frobenius-monodromy model over a field `K`: an invertible
upper-triangular Frobenius matrix `frobMat` in Jordan-block-compatible form
(`Commute (frobDiagPart frobMat) frobMat`) paired with a nilpotent monodromy matrix `monodromyMat`
satisfying `frobMat * monodromyMat = normScalar • (monodromyMat * frobMat)`. -/
structure TriangularFrobWD (n : ℕ) (K : Type*) [Field K] where
  /-- Invertible upper-triangular Frobenius matrix `A`. -/
  frobMat : Matrix (Fin n) (Fin n) K
  /-- Nilpotent monodromy matrix `N`. -/
  monodromyMat : Matrix (Fin n) (Fin n) K
  /-- Norm scalar `q : K` in `A * N = q • (N * A)`. -/
  normScalar : K
  /-- Upper-triangularity of `frobMat`. -/
  isUpperTriangular_frob : frobMat.IsUpperTriangular
  /-- Invertibility of `frobMat` in `Matrix (Fin n) (Fin n) K`. -/
  isUnit_frob : IsUnit frobMat
  /-- Jordan-block compatibility `Commute (frobDiagPart frobMat) frobMat`. -/
  commute_diagPart : Commute (frobDiagPart frobMat) frobMat
  /-- Nilpotency of the monodromy matrix `monodromyMat`. -/
  isNilpotent_monodromy : IsNilpotent monodromyMat
  /-- Matrix intertwining identity `frobMat * monodromyMat = q • (monodromyMat * frobMat)`. -/
  frob_monodromy_comm : frobMat * monodromyMat = normScalar • (monodromyMat * frobMat)

section TriangularFrobWDTheory

variable {n : ℕ} {K : Type*} [Field K]

/-- Extensionality of `TriangularFrobWD` across `(frobMat, monodromyMat, normScalar)`. -/
theorem TriangularFrobWD.ext {T₁ T₂ : TriangularFrobWD n K}
    (hfrob : T₁.frobMat = T₂.frobMat) (hmon : T₁.monodromyMat = T₂.monodromyMat)
    (hnorm : T₁.normScalar = T₂.normScalar) : T₁ = T₂ := by
  cases T₁
  cases T₂
  subst hfrob hmon hnorm
  rfl

/-- Completeness and spectral sum of `diagEigProj A` over the image of `Matrix.diag A`. -/
theorem diagEigProj_sums [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) :
    (∑ μ ∈ Finset.univ.image (Matrix.diag A), diagEigProj A μ = 1) ∧
      (∑ μ ∈ Finset.univ.image (Matrix.diag A), μ • diagEigProj A μ = frobDiagPart A) := by
  constructor
  · ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.sum_apply, Matrix.one_apply_eq, Finset.sum_eq_single (A i i)]
      · simp [diagEigProj]
      · exact fun μ _ hμ ↦ by simp [diagEigProj, show ¬ A i i = μ from hμ.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [Matrix.sum_apply, Matrix.one_apply_ne hij]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [diagEigProj, hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.sum_apply, diagPart_apply_self, Finset.sum_eq_single (A i i)]
      · simp [diagEigProj]
      · exact fun μ _ hμ ↦ by simp [diagEigProj, show ¬ A i i = μ from hμ.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [Matrix.sum_apply, diagPart_apply_of_ne A hij]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [diagEigProj, hij]

/-- In any `TriangularFrobWD`, `(frobMat - μ • 1) ^ n` annihilates `diagEigProj frobMat μ`. -/
theorem TriangularFrobWD.pow_sub_mul_diagEigProj_eq_zero (T : TriangularFrobWD n K) (μ : K) :
    ((T.frobMat - μ • 1) ^ n) * diagEigProj T.frobMat μ = 0 := by
  have hcomm_p : Commute (unipPart T.frobMat) (diagEigProj T.frobMat μ) := by
    change unipPart T.frobMat * diagEigProj T.frobMat μ =
      diagEigProj T.frobMat μ * unipPart T.frobMat
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [diagEigProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    · simp only [diagEigProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
        unipPart_apply_of_ne T.frobMat hij]
      by_cases hAij : T.frobMat i j = 0
      · simp [hAij]
      · rw [(commute_diagPart_iff T.frobMat).mp T.commute_diagPart i j hAij, mul_comm]
  have hbase : (T.frobMat - μ • 1) * diagEigProj T.frobMat μ =
      unipPart T.frobMat * diagEigProj T.frobMat μ := by
    have hd : (frobDiagPart T.frobMat - μ • 1) * diagEigProj T.frobMat μ = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hμi : T.frobMat i i = μ
        · simp [diagEigProj, Matrix.mul_diagonal, hμi]
        · simp [diagEigProj, Matrix.mul_diagonal, hμi]
      · simp [diagEigProj, Matrix.mul_diagonal, diagPart_apply_of_ne T.frobMat hij, hij]
    have hsplit :
        T.frobMat - μ • 1 = (frobDiagPart T.frobMat - μ • 1) + unipPart T.frobMat := by
      rw [unipPart]
      abel
    rw [hsplit, add_mul, hd, zero_add]
  have hstep : ∀ k : ℕ, ((T.frobMat - μ • 1) ^ k) * diagEigProj T.frobMat μ =
      (unipPart T.frobMat ^ k) * diagEigProj T.frobMat μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ((T.frobMat - μ • 1) ^ (k + 1)) * diagEigProj T.frobMat μ
          = (T.frobMat - μ • 1) * (((T.frobMat - μ • 1) ^ k) * diagEigProj T.frobMat μ) := by
            rw [pow_succ', mul_assoc]
        _ = ((T.frobMat - μ • 1) * diagEigProj T.frobMat μ) * (unipPart T.frobMat ^ k) := by
            rw [ih, (hcomm_p.pow_left k).eq, mul_assoc]
        _ = diagEigProj T.frobMat μ * (unipPart T.frobMat * unipPart T.frobMat ^ k) := by
            rw [hbase, hcomm_p.eq, mul_assoc]
        _ = (unipPart T.frobMat ^ (k + 1)) * diagEigProj T.frobMat μ := by
            rw [← pow_succ', (hcomm_p.pow_left (k + 1)).eq]
  rw [hstep n, pow_unipPart_eq_zero T.isUpperTriangular_frob, zero_mul]

/-- Canonical realization of any `TriangularFrobWD n K` as a `JordanFrobeniusPair K (Fin n → K)`
via `Matrix.toLin'`, with `frobSS = toLin' (frobDiagPart frobMat)` and
`frobUnip = toLin' (unipPart frobMat)`. -/
noncomputable def TriangularFrobWD.toJordanFrobeniusPair (T : TriangularFrobWD n K) :
    JordanFrobeniusPair K (Fin n → K) where
  frob := Matrix.toLin' T.frobMat
  frobSS := Matrix.toLin' (frobDiagPart T.frobMat)
  frobUnip := Matrix.toLin' (unipPart T.frobMat)
  monodromy := Matrix.toLin' T.monodromyMat
  normScalar := T.normScalar
  specSupport := @Finset.image _ _ (Classical.decEq K) (Matrix.diag T.frobMat) Finset.univ
  eigProj := fun μ ↦ Matrix.toLin' (diagEigProj T.frobMat μ)
  nilpBound := n
  frob_eq_add := by rw [← map_add, diagPart_add_unipPart]
  commute_ss_unip := by
    have hsu : Commute (frobDiagPart T.frobMat) (unipPart T.frobMat) :=
      T.commute_diagPart.sub_right (Commute.refl (frobDiagPart T.frobMat))
    change (Matrix.toLin' (frobDiagPart T.frobMat)).comp (Matrix.toLin' (unipPart T.frobMat)) =
      (Matrix.toLin' (unipPart T.frobMat)).comp (Matrix.toLin' (frobDiagPart T.frobMat))
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hsu.eq]
  isNilpotent_unip := ⟨n, by
    change (Matrix.toLinAlgEquiv' (unipPart T.frobMat)) ^ n = 0
    rw [← map_pow, pow_unipPart_eq_zero T.isUpperTriangular_frob, map_zero]⟩
  isNilpotent_monodromy := by
    rcases T.isNilpotent_monodromy with ⟨k, hk⟩
    exact ⟨k, by
      change (Matrix.toLinAlgEquiv' T.monodromyMat) ^ k = 0
      rw [← map_pow, hk, map_zero]⟩
  frob_monodromy_comm := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, T.frob_monodromy_comm, map_smul]
  sum_eigProj := by
    rw [← map_sum, (@diagEigProj_sums n K _ (Classical.decEq K) T.frobMat).1, Matrix.toLin'_one]
    rfl
  eigProj_idem := fun μ _ ↦ by rw [← Matrix.toLin'_mul, (diagEigProj_mul T.frobMat μ μ).1]
  eigProj_orthog := fun μ _ ν _ hne ↦ by
    rw [← Matrix.toLin'_mul, (diagEigProj_mul T.frobMat μ ν).2 hne, map_zero]
  eigProj_zero_of_notMem := by
    intro μ hμ
    have hz : diagEigProj T.frobMat μ = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : ¬ T.frobMat i i = μ := fun heq ↦
          hμ ((@Finset.mem_image (Fin n) K (Classical.decEq K) (Matrix.diag T.frobMat)
            Finset.univ μ).mpr ⟨i, Finset.mem_univ i, heq⟩)
        simp [diagEigProj, hne]
      · simp [diagEigProj, hij]
    rw [hz, map_zero]
  frobSS_eq_sum := by
    rw [← (@diagEigProj_sums n K _ (Classical.decEq K) T.frobMat).2, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ map_smul _ _ _
  genEigen_proj_pow_zero := fun μ _ ↦ by
    have hlin :
        ((Matrix.toLin' T.frobMat - algebraMap K _ μ) ^ n).comp
            (Matrix.toLin' (diagEigProj T.frobMat μ)) =
          Matrix.toLin' (((T.frobMat - μ • 1) ^ n) * diagEigProj T.frobMat μ) := by
      change ((Matrix.toLinAlgEquiv' T.frobMat - μ • 1) ^ n) *
          Matrix.toLinAlgEquiv' (diagEigProj T.frobMat μ) =
        Matrix.toLinAlgEquiv' (((T.frobMat - μ • 1) ^ n) * diagEigProj T.frobMat μ)
      rw [map_mul, map_pow, map_sub, map_smul, map_one]
    rw [hlin, T.pow_sub_mul_diagEigProj_eq_zero μ, map_zero]

/-- Matrix form of Deligne's Lemma 8.4: in every `TriangularFrobWD`, `frobDiagPart frobMat`
satisfies `frobDiagPart frobMat * monodromyMat = normScalar • (monodromyMat * frobDiagPart _)`. -/
theorem TriangularFrobWD.diagPart_monodromy_comm (T : TriangularFrobWD n K) :
    frobDiagPart T.frobMat * T.monodromyMat =
      T.normScalar • (T.monodromyMat * frobDiagPart T.frobMat) := by
  apply Matrix.toLin'.injective
  simpa only [TriangularFrobWD.toJordanFrobeniusPair, ← Matrix.toLin'_mul, map_smul] using
    T.toJordanFrobeniusPair.frobSS_monodromy_comm

/-- Matrix companion to Deligne's Lemma 8.4: `unipPart frobMat` also satisfies
`unipPart frobMat * monodromyMat = normScalar • (monodromyMat * unipPart frobMat)`. -/
theorem TriangularFrobWD.unipPart_monodromy_comm (T : TriangularFrobWD n K) :
    unipPart T.frobMat * T.monodromyMat = T.normScalar • (T.monodromyMat * unipPart T.frobMat) := by
  rw [unipPart, sub_mul, mul_sub, smul_sub, T.frob_monodromy_comm, T.diagPart_monodromy_comm]

/-- **Matrix Frobenius semisimplification** `(frobDiagPart A, N)` on `TriangularFrobWD n K`,
preserving `monodromyMat` while replacing `frobMat` by its diagonal semisimple part. -/
def TriangularFrobWD.frobSemisimp (T : TriangularFrobWD n K) : TriangularFrobWD n K where
  frobMat := frobDiagPart T.frobMat
  monodromyMat := T.monodromyMat
  normScalar := T.normScalar
  isUpperTriangular_frob := isUpperTriangular_diagPart T.frobMat
  isUnit_frob := (isUnit_frobDiagPart_iff T.isUpperTriangular_frob).mpr T.isUnit_frob
  commute_diagPart := by rw [diagPart_idempotent]
  isNilpotent_monodromy := T.isNilpotent_monodromy
  frob_monodromy_comm := T.diagPart_monodromy_comm

/-- **Matrix naive semisimplification** `(frobDiagPart A, 0)` on `TriangularFrobWD n K`, erasing
`monodromyMat`. -/
def TriangularFrobWD.naiveSemisimp (T : TriangularFrobWD n K) : TriangularFrobWD n K :=
  { T.frobSemisimp with
    monodromyMat := 0
    isNilpotent_monodromy := IsNilpotent.zero
    frob_monodromy_comm := by simp }

/-- Matrix Frobenius semisimplification preserves trace, determinant, characteristic polynomial,
and monodromy, and is idempotent. -/
theorem TriangularFrobWD.frobSemisimp_invariants (T : TriangularFrobWD n K) :
    Matrix.trace T.frobSemisimp.frobMat = Matrix.trace T.frobMat ∧
      Matrix.det T.frobSemisimp.frobMat = Matrix.det T.frobMat ∧
      Matrix.charpoly T.frobSemisimp.frobMat = Matrix.charpoly T.frobMat ∧
      T.frobSemisimp.monodromyMat = T.monodromyMat ∧
      T.frobSemisimp.frobSemisimp = T.frobSemisimp := by
  have hf : T.frobSemisimp.frobMat = frobDiagPart T.frobMat := rfl
  refine ⟨?_, ?_, ?_, rfl, TriangularFrobWD.ext (diagPart_idempotent T.frobMat) rfl rfl⟩
  · rw [hf, trace_diagPart_eq]
  · rw [hf, det_diagPart_eq T.isUpperTriangular_frob]
  · rw [hf, charpoly_diagPart_eq T.isUpperTriangular_frob]

/-- Matrix Frobenius semisimplification coincides with naive semisimplification if and only if
`T.monodromyMat = 0`. -/
theorem TriangularFrobWD.frobSemisimp_eq_naiveSemisimp_iff (T : TriangularFrobWD n K) :
    T.frobSemisimp = T.naiveSemisimp ↔ T.monodromyMat = 0 :=
  ⟨congrArg TriangularFrobWD.monodromyMat, fun h ↦ TriangularFrobWD.ext rfl h rfl⟩

end TriangularFrobWDTheory

/-! ### Section 5: Concrete Ground Producers for Every Structure -/

section GroundProducers

/-- Upper-triangularity criterion for concrete `2 × 2` matrices `Matrix.of ![![a, b], ![0, d]]`. -/
theorem isUpperTriangular_fin_two {R : Type*} [Zero R] (a b d : R) :
    (Matrix.of ![![a, b], ![0, d]]).IsUpperTriangular := by
  intro i j hji
  fin_cases i
  · fin_cases j
    · exact absurd hji (by decide)
    · exact absurd hji (by decide)
  · fin_cases j
    · rfl
    · exact absurd hji (by decide)

/-- Upper-triangularity criterion for concrete `3 × 3` matrices. -/
theorem isUpperTriangular_fin_three {R : Type*} [Zero R] (a b c d e f : R) :
    (Matrix.of ![![a, b, c], ![0, d, e], ![0, 0, f]]).IsUpperTriangular := by
  intro i j hji
  fin_cases i
  · fin_cases j
    · exact absurd hji (by decide)
    · exact absurd hji (by decide)
    · exact absurd hji (by decide)
  · fin_cases j
    · rfl
    · exact absurd hji (by decide)
    · exact absurd hji (by decide)
  · fin_cases j
    · rfl
    · rfl
    · exact absurd hji (by decide)

/-- Entrywise equality criterion for `2 × 2` matrices. -/
theorem matrix_fin_two_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Entrywise equality criterion for `3 × 3` matrices. -/
theorem matrix_fin_three_ext {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

/-- Linear equivalence `(Fin n → K) ≃ₗ[K] (Fin n → K)` attached to mutually inverse matrices. -/
noncomputable def linearEquivOfMatrixInv {n : ℕ} {K : Type*} [Field K]
    (M Minv : Matrix (Fin n) (Fin n) K) (hleft : Minv * M = 1) (hright : M * Minv = 1) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun := Matrix.toLin' M
  invFun := Matrix.toLin' Minv
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hleft, Matrix.toLin'_one, LinearMap.id_apply]
  right_inv v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hright, Matrix.toLin'_one, LinearMap.id_apply]

/-- Upper-triangular `2 × 2` unipotent shear Frobenius-monodromy model
`frobMat = ![![1, u], ![0, 1]]`, `monodromyMat = 0`, `normScalar = q` over any field `K`. -/
def unipotentShearTriangular (K : Type*) [Field K] (q u : K) : TriangularFrobWD 2 K where
  frobMat := Matrix.of ![![1, u], ![0, 1]]
  monodromyMat := 0
  normScalar := q
  isUpperTriangular_frob := isUpperTriangular_fin_two 1 u 1
  isUnit_frob := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  commute_diagPart := by
    have hd : frobDiagPart (Matrix.of ![![(1 : K), u], ![0, 1]]) = 1 :=
      matrix_fin_two_ext (by simp [frobDiagPart]) rfl rfl (by simp [frobDiagPart])
    rw [hd]
    exact Commute.one_left _
  isNilpotent_monodromy := IsNilpotent.zero
  frob_monodromy_comm := by simp

/-- Associated `JordanFrobeniusPair` for the `2 × 2` unipotent shear family. -/
noncomputable def unipotentShearPair (K : Type*) [Field K] (q u : K) :
    JordanFrobeniusPair K (Fin 2 → K) :=
  (unipotentShearTriangular K q u).toJordanFrobeniusPair

/-- Whenever `u ≠ 0`, `unipotentShearPair K q u` has genuinely nonzero unipotent Frobenius part,
yet Frobenius semisimplification collapses the entire shear family `u : K` to `(1, 0)`. -/
theorem unipotentShear_collapse (K : Type*) [Field K] (q u : K) :
    (unipotentShearTriangular K q u).frobSemisimp = unipotentShearTriangular K q 0 ∧
      (u ≠ 0 → (unipotentShearPair K q u).frobUnip ≠ 0) ∧
      (unipotentShearPair K q u).frobSemisimp.frob = 1 ∧
      (unipotentShearPair K q u).frobSemisimp.monodromy = 0 := by
  refine ⟨TriangularFrobWD.ext (matrix_fin_two_ext rfl rfl rfl rfl) rfl rfl, ?_, ?_, ?_⟩
  · intro hu hzero
    have hlin : Matrix.toLin' (unipPart (unipotentShearTriangular K q u).frobMat) = 0 := hzero
    have hm := Matrix.toLin'.injective (hlin.trans (map_zero Matrix.toLin').symm)
    have h01 := congrFun (congrFun hm 0) 1
    rw [unipPart_apply_of_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact hu h01
  · rw [JordanFrobeniusPair.frobSemisimp_frob]
    change Matrix.toLin' (frobDiagPart (unipotentShearTriangular K q u).frobMat) = 1
    have hd : frobDiagPart (unipotentShearTriangular K q u).frobMat = 1 :=
      matrix_fin_two_ext (by simp [unipotentShearTriangular, frobDiagPart]) rfl rfl
        (by simp [unipotentShearTriangular, frobDiagPart])
    rw [hd, Matrix.toLin'_one]
    rfl
  · rw [JordanFrobeniusPair.frobSemisimp_monodromy]
    exact map_zero Matrix.toLin'

/-- Deformed `3 × 3` Steinberg upper-triangular Weil-Deligne pair with repeated eigenvalue `q` and
internal unipotent shear `u` (`frobMat = ![![q, u, 0], ![0, q, 0], ![0, 0, 1]]`,
`monodromyMat = ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]`, `normScalar = q`). -/
def deformedSteinbergTriangular (K : Type*) [Field K] (q : Kˣ) (u : K) :
    TriangularFrobWD 3 K where
  frobMat := Matrix.of ![![(q : K), u, 0], ![0, (q : K), 0], ![0, 0, 1]]
  monodromyMat := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
  normScalar := (q : K)
  isUpperTriangular_frob := isUpperTriangular_fin_three (q : K) u 0 (q : K) 0 1
  isUnit_frob := by
    rw [Matrix.isUnit_iff_isUnit_det,
      Matrix.det_of_isUpperTriangular (isUpperTriangular_fin_three (q : K) u 0 (q : K) 0 1),
      Fin.prod_univ_three]
    have hdet :
        (Matrix.of ![![(q : K), u, 0], ![0, (q : K), 0], ![0, 0, 1]] 0 0 *
            Matrix.of ![![(q : K), u, 0], ![0, (q : K), 0], ![0, 0, 1]] 1 1) *
          Matrix.of ![![(q : K), u, 0], ![0, (q : K), 0], ![0, 0, 1]] 2 2 =
        (q : K) * (q : K) := by simp
    rw [hdet]
    exact q.isUnit.mul q.isUnit
  commute_diagPart := by
    rw [commute_diagPart_iff]
    intro i j hij
    by_cases heq : i = j
    · rw [heq]
    · fin_cases i
      · fin_cases j
        · exact False.elim (heq rfl)
        · rfl
        · exact False.elim (hij rfl)
      · fin_cases j
        · exact False.elim (hij rfl)
        · exact False.elim (heq rfl)
        · exact False.elim (hij rfl)
      · fin_cases j
        · exact False.elim (hij rfl)
        · exact False.elim (hij rfl)
        · exact False.elim (heq rfl)
  isNilpotent_monodromy := by
    refine ⟨3, pow_eq_zero_of_isUpperTriangular_diag_zero (isUpperTriangular_fin_three 0 0 1 0 0 0)
      fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
  frob_monodromy_comm := matrix_fin_three_ext
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.mul_apply, Fin.sum_univ_three])

/-- Associated `3`-dimensional `JordanFrobeniusPair` for `deformedSteinbergTriangular K q u`. -/
noncomputable def deformedSteinbergPair (K : Type*) [Field K] (q : Kˣ) (u : K) :
    JordanFrobeniusPair K (Fin 3 → K) :=
  (deformedSteinbergTriangular K q u).toJordanFrobeniusPair

/-- Joint non-degeneracy and selective semisimplification on `deformedSteinbergPair`: when `u ≠ 0`,
both `frobUnip ≠ 0` and `monodromy ≠ 0` hold simultaneously, and Frobenius semisimplification
annihilates the unipotent shear `u` while keeping `monodromy ≠ 0` intact. -/
theorem deformedSteinberg_frobSemisimp_preserves_monodromy (K : Type*) [Field K] (q : Kˣ) (u : K) :
    (deformedSteinbergTriangular K q u).frobSemisimp = deformedSteinbergTriangular K q 0 ∧
      (u ≠ 0 → (deformedSteinbergPair K q u).frobUnip ≠ 0) ∧
      (deformedSteinbergPair K q u).monodromy ≠ 0 ∧
      (deformedSteinbergPair K q u).frobSemisimp.frobUnip = 0 ∧
      (deformedSteinbergPair K q u).frobSemisimp.monodromy ≠ 0 := by
  have hmon_ne : (deformedSteinbergPair K q u).monodromy ≠ 0 := fun hzero ↦ by
    have hlin : Matrix.toLin' (deformedSteinbergTriangular K q u).monodromyMat = 0 := hzero
    exact one_ne_zero
      (congrFun (congrFun (Matrix.toLin'.injective (hlin.trans (map_zero Matrix.toLin').symm)) 0) 2)
  refine ⟨TriangularFrobWD.ext (matrix_fin_three_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl,
    fun hu hzero ↦ ?_, hmon_ne, rfl, hmon_ne⟩
  have hlin : Matrix.toLin' (unipPart (deformedSteinbergTriangular K q u).frobMat) = 0 := hzero
  have h01 :=
    congrFun (congrFun (Matrix.toLin'.injective (hlin.trans (map_zero Matrix.toLin').symm)) 0) 1
  rw [unipPart_apply_of_ne _ (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact hu h01

/-- Classical `2 × 2` Steinberg Weil-Deligne matrix pair `(diag(q, 1), ![![0, 1], ![0, 0]])`. -/
def steinbergTriangular (K : Type*) [Field K] (q : Kˣ) : TriangularFrobWD 2 K where
  frobMat := Matrix.of ![![(q : K), 0], ![0, 1]]
  monodromyMat := Matrix.of ![![0, 1], ![0, 0]]
  normScalar := (q : K)
  isUpperTriangular_frob := isUpperTriangular_fin_two (q : K) 0 1
  isUnit_frob := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    exact q.isUnit
  commute_diagPart := by
    have hd : frobDiagPart (Matrix.of ![![(q : K), 0], ![0, 1]]) =
        Matrix.of ![![(q : K), 0], ![0, 1]] :=
      matrix_fin_two_ext (by simp [frobDiagPart]) rfl rfl (by simp [frobDiagPart])
    rw [hd]
  isNilpotent_monodromy := by
    refine ⟨2, pow_eq_zero_of_isUpperTriangular_diag_zero (isUpperTriangular_fin_two 0 1 0)
      fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · rfl
  frob_monodromy_comm :=
    matrix_fin_two_ext
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Associated `2`-dimensional Steinberg `JordanFrobeniusPair`. -/
noncomputable def steinbergPair (K : Type*) [Field K] (q : Kˣ) :
    JordanFrobeniusPair K (Fin 2 → K) :=
  (steinbergTriangular K q).toJordanFrobeniusPair

/-- Unramified principal series `2 × 2` matrix pair `(diag(q, 1), 0)` sharing the exact Frobenius
eigenvalues of `steinbergTriangular K q` with zero monodromy. -/
def unramifiedPrincipalTriangular (K : Type*) [Field K] (q : Kˣ) : TriangularFrobWD 2 K :=
  { steinbergTriangular K q with
    monodromyMat := 0
    isNilpotent_monodromy := IsNilpotent.zero
    frob_monodromy_comm := by simp }

/-- Associated `2`-dimensional unramified principal series `JordanFrobeniusPair`. -/
noncomputable def unramifiedPrincipalPair (K : Type*) [Field K] (q : Kˣ) :
    JordanFrobeniusPair K (Fin 2 → K) :=
  (unramifiedPrincipalTriangular K q).toJordanFrobeniusPair

/-- First non-identity `WDPairEquiv` ground producer: diagonal basis rescaling `diag(u⁻¹, 1)`
intertwines `unipotentShearPair K q u` (`u : Kˣ`) with `unipotentShearPair K q 1`. -/
noncomputable def shearRescaleEquiv (K : Type*) [Field K] (q : K) (u : Kˣ) :
    WDPairEquiv (unipotentShearPair K q (u : K)) (unipotentShearPair K q 1) where
  equiv :=
    linearEquivOfMatrixInv
      (Matrix.diagonal ![((u⁻¹ : Kˣ) : K), 1]) (Matrix.diagonal ![(u : K), 1])
      (matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp))
      (matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp))
  map_frob := by
    change (Matrix.toLin' (Matrix.diagonal ![((u⁻¹ : Kˣ) : K), 1])).comp
        (Matrix.toLin' (Matrix.of ![![1, (u : K)], ![0, 1]])) =
      (Matrix.toLin' (Matrix.of ![![1, 1], ![0, 1]])).comp
        (Matrix.toLin' (Matrix.diagonal ![((u⁻¹ : Kˣ) : K), 1]))
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (matrix_fin_two_ext
      (by simp [Matrix.diagonal_mul, Matrix.mul_diagonal])
      (by simp [Matrix.diagonal_mul, Matrix.mul_diagonal])
      (by simp [Matrix.diagonal_mul, Matrix.mul_diagonal])
      (by simp [Matrix.diagonal_mul, Matrix.mul_diagonal]))
  map_monodromy := by
    change (Matrix.toLin' _).comp (Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) K)) =
      (Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) K)).comp (Matrix.toLin' _)
    simp

/-- Second non-identity `WDPairEquiv` ground producer: nonzero scalar homothety `v ↦ c • v`
(`c : Kˣ`) is an automorphism of `steinbergPair K q` preserving nonzero monodromy. -/
noncomputable def steinbergHomothetyEquiv (K : Type*) [Field K] (q c : Kˣ) :
    WDPairEquiv (steinbergPair K q) (steinbergPair K q) where
  equiv :=
    { toFun := fun v ↦ (c : K) • v
      invFun := fun v ↦ ((c⁻¹ : Kˣ) : K) • v
      map_add' := fun x y ↦ smul_add (c : K) x y
      map_smul' := fun r x ↦ smul_comm (c : K) r x
      left_inv := fun v ↦ by simp [smul_smul]
      right_inv := fun v ↦ by simp [smul_smul] }
  map_frob := LinearMap.ext fun v ↦ (map_smul (steinbergPair K q).frob (c : K) v).symm
  map_monodromy := LinearMap.ext fun v ↦ (map_smul (steinbergPair K q).monodromy (c : K) v).symm

/-- Sanity check confirming `steinbergHomothetyEquiv` is non-identity whenever `c ≠ 1`. -/
theorem steinbergHomothetyEquiv_ne_refl (K : Type*) [Field K] (q : Kˣ) {c : Kˣ} (hc : c ≠ 1) :
    (steinbergHomothetyEquiv K q c).equiv ≠ LinearEquiv.refl K (Fin 2 → K) := by
  intro heq
  have h1 := congrFun (congrArg (fun e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) ↦ e ![1, 0]) heq) 0
  change ((c : K) • (![1, 0] : Fin 2 → K)) 0 = (1 : K) at h1
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h1
  exact hc (Units.ext h1)

end GroundProducers

/-! ### Section 6: Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1 (Naive Semisimplification Loses Steinberg Monodromy)**: for every
field `K` and `q : Kˣ`, `steinbergPair K q` and `unramifiedPrincipalPair K q` remain
non-isomorphic under `WDPairEquiv` after Frobenius semisimplification (`IsEmpty`), whereas naive
semisimplification collapses both matrix and module models to the exact same object. -/
theorem naive_semisimp_loses_steinberg_monodromy (K : Type*) [Field K] (q : Kˣ) :
    IsEmpty (WDPairEquiv (steinbergPair K q).frobSemisimp
        (unramifiedPrincipalPair K q).frobSemisimp) ∧
      (steinbergTriangular K q).naiveSemisimp =
        (unramifiedPrincipalTriangular K q).naiveSemisimp ∧
      (steinbergPair K q).naiveSemisimp = (unramifiedPrincipalPair K q).naiveSemisimp := by
  have hunram0 : (unramifiedPrincipalPair K q).frobSemisimp.monodromy = 0 := by
    rw [JordanFrobeniusPair.frobSemisimp_monodromy]
    exact map_zero Matrix.toLin'
  refine ⟨⟨fun e ↦ ?_⟩, rfl, JordanFrobeniusPair.ext rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have hmon0 : (steinbergPair K q).frobSemisimp.monodromy = 0 :=
    (e.monodromy_eq_zero_iff).mpr hunram0
  rw [JordanFrobeniusPair.frobSemisimp_monodromy] at hmon0
  have hlin : Matrix.toLin' (steinbergTriangular K q).monodromyMat = 0 := hmon0
  exact one_ne_zero
    (congrFun (congrFun (Matrix.toLin'.injective (hlin.trans (map_zero Matrix.toLin').symm)) 0) 1)

/-- **Sharpness Counterexample 2 (Non-Commuting Additive Split Fails Monodromy Compatibility)**:
splitting `A = ![![2, 1], ![0, 1]]` without `Commute B C` as `B = ![![2, 0], ![1, 1]]` and
`C = ![![0, 1], ![-1, 0]]` preserves `A = B + C` and `A * N = 2 • (N * A)` for
`N = ![![0, 1], ![0, 0]]`, yet both `B * N = 2 • (N * B)` and `C * N = 2 • (N * C)` fail. -/
theorem non_commuting_split_fails_monodromy_law :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 0], ![1, 1]]
    let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![-1, 0]]
    let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    A = B + C ∧ N ^ 2 = 0 ∧ A * N = (2 : ℚ) • (N * A) ∧ ¬ Commute B C ∧
      B * N ≠ (2 : ℚ) • (N * B) ∧ C * N ≠ (2 : ℚ) • (N * C) := by
  dsimp only
  refine ⟨matrix_fin_two_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pow_eq_zero_of_isUpperTriangular_diag_zero (isUpperTriangular_fin_two 0 1 0) fun i ↦ by
      fin_cases i
      · rfl
      · rfl,
    matrix_fin_two_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]),
    fun hcomm ↦ ?_, fun hBN ↦ ?_, fun hCN ↦ ?_⟩
  · have h00 := congrFun (congrFun hcomm.eq 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num at h00
  · have h11 := congrFun (congrFun hBN 1) 1
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h11
    norm_num at h11
  · have h11 := congrFun (congrFun hCN 1) 1
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h11
    norm_num at h11

/-- **Sharpness Counterexample 3 (Dropping `Commute` Alone in Semisimple-Nilpotent Splitting)**:
even when `B = frobDiagPart A` is genuinely diagonal semisimple and `C = unipPart A` is genuinely
nilpotent (`C ^ 2 = 0`), if `Commute B C` fails (`A = ![![2, 1], ![0, 1]]`), there exists a
nilpotent monodromy matrix `N = ![![-1, -1], ![1, 1]]` satisfying `A * N = (1 / 2) • (N * A)` for
which `frobDiagPart A * N ≠ (1 / 2) • (N * frobDiagPart A)`. -/
theorem non_commuting_nilpotent_split_fails_monodromy_law :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := frobDiagPart A
    let C : Matrix (Fin 2) (Fin 2) ℚ := unipPart A
    let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-1, -1], ![1, 1]]
    A = B + C ∧ C ^ 2 = 0 ∧ N ^ 2 = 0 ∧ A * N = (1 / 2 : ℚ) • (N * A) ∧
      ¬ Commute B C ∧ B * N ≠ (1 / 2 : ℚ) • (N * B) := by
  dsimp only
  refine ⟨(diagPart_add_unipPart _).symm, pow_unipPart_eq_zero (isUpperTriangular_fin_two 2 1 1),
    by
      rw [sq]
      exact matrix_fin_two_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]),
    matrix_fin_two_ext (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [Matrix.mul_apply, Fin.sum_univ_two]),
    fun hcomm ↦ ?_, fun hBN ↦ ?_⟩
  · have h01 := congrFun (congrFun hcomm.eq 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    norm_num [frobDiagPart, unipPart] at h01
  · have h00 := congrFun (congrFun hBN 0) 0
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h00
    norm_num [frobDiagPart] at h00

end SharpnessCounterexamples

/-- Concrete rank-two unipotent Frobenius shear model over `ℚ` at norm `2` and shear `1`. -/
def ratShearTwoTriangular : TriangularFrobWD 2 ℚ :=
  unipotentShearTriangular ℚ 2 1

/-- Concrete rank-three deformed Steinberg model over `ℚ` at norm `2` and deformation `1`. -/
def ratDeformedSteinbergThree : TriangularFrobWD 3 ℚ :=
  deformedSteinbergTriangular ℚ (Units.mk0 2 (by norm_num)) 1

/-- Underlying `JordanFrobeniusPair` of `ratShearTwoTriangular` on `Fin 2 → ℚ`. -/
noncomputable def ratShearTwoPair : JordanFrobeniusPair ℚ (Fin 2 → ℚ) :=
  ratShearTwoTriangular.toJordanFrobeniusPair

/-- Underlying `JordanFrobeniusPair` of `ratDeformedSteinbergThree` on `Fin 3 → ℚ`. -/
noncomputable def ratDeformedSteinbergThreePair : JordanFrobeniusPair ℚ (Fin 3 → ℚ) :=
  ratDeformedSteinbergThree.toJordanFrobeniusPair

/-- Concrete rescaling equivalence between shear `2` and shear `1` on `Fin 2 → ℚ`. -/
noncomputable def ratShearRescaleTwoEquiv :
    WDPairEquiv (unipotentShearPair ℚ 2 ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ))
      (unipotentShearPair ℚ 2 1) :=
  shearRescaleEquiv ℚ 2 (Units.mk0 2 (by norm_num))

/-- Concrete homothety `3 • id` self-equivalence on the dyadic rank-two Steinberg pair over `ℚ`. -/
noncomputable def ratSteinbergTripleEquiv :
    WDPairEquiv (steinbergPair ℚ (Units.mk0 2 (by norm_num)))
      (steinbergPair ℚ (Units.mk0 2 (by norm_num))) :=
  steinbergHomothetyEquiv ℚ (Units.mk0 2 (by norm_num)) (Units.mk0 3 (by norm_num))

end GaloisRepresentations.FrobeniusSemisimp
