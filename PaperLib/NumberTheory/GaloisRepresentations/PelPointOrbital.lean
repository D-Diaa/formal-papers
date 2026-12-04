module

public import PaperLib.NumberTheory.GaloisRepresentations.PelShimura.HondaTateTriple
public import PaperLib.NumberTheory.GaloisRepresentations.PelShimura.TwistedOrbitalSum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honda–Tate–Kottwitz Point Counting and Endoscopic Orbital Stabilization

This module formalizes the fixed-point parameterization, gauge and Hecke cocenter invariance, and
endoscopic $\kappa$-orbital Fourier stabilization for polarized CM-equipped abelian varieties with
prime-to-$p$ level structure over finite fields, following R. E. Kottwitz (1992), *J. Amer. Math.
Soc.* 5, 373–444, and S. W. Shin (2011), *Ann. of Math.* (2) 173, 1645–1741:

1. **Parameterized PEL isogeny classes and Frobenius-iterate scaling (`PelKottwitzTripleEntry`)**:
   couples a `HondaTateTriple` `(γ₀, γ_mat, δ_mat)` with prime-to-$p$ and crystalline group
   representatives `(γ, δ) ∈ G × H`, Kottwitz global inner-twist volume `c(γ₀)`, and cohomological
   obstruction `α ∈ ZMod m`, together with local contributions `pelIsogenyContribution`, the
   character-filtered trace `kottwitzPelPointTrace`, and degree-$r$ Frobenius scaling
   `PelOrbitalFactor.atDegree` and `PelKottwitzTripleEntry.frobIterate`.
2. **Kottwitz unobstructed fixed-point orbital formula**
   (`kottwitzPelPointTrace_eq_unobstructed_sum`):
   proves that for any primitive $m$-th root of unity `ζ`, `kottwitzPelPointTrace` expands as the
   sum over unobstructed Kottwitz triples (`obstruction = 0`) of factored volume-normalized
   away-from-$p$ orbital and at-$p$ $\sigma$-twisted orbital integrals, and decomposes the naive
   Hasse-principle sum into `kottwitzPelPointTrace` plus the obstructed defect sum.
3. **Simultaneous adelic-crystalline gauge and Hecke cocenter invariance**:
   defines `PelKottwitzTripleEntry.gaugeTransform`, proves preservation of rational Frobenius
   characteristic polynomial, trace, determinant, and crystalline $\sigma$-norm trace, proves
   exact equivariance under $r$-fold Frobenius iteration, and proves gauge invariance, Hecke
   bilinearity, and Hecke commutator vanishing of `kottwitzPelPointTrace`.
4. **Endoscopic $\kappa$-orbital Fourier stabilization and Type-A unitary collapse**:
   defines `kappaEndoscopicOrbitalSum`, proves Fubini Fourier stabilization into the average of
   endoscopic modes, isolates the dominant $k = 0$ group term from the proper elliptic endoscopic
   correction ($k \neq 0$), and proves Kottwitz §19 Type-A unitary stabilization when all
   cohomological obstructions vanish.
5. **Concrete `0`-axiom point-count producers and sharpness counterexamples**:
   evaluates `splitSymmThreePelFamily` on $S_3$ and `endoscopicSwapPelFamily` on quadratic-swap
   $S_2 \times S_2$, and constructs explicit counterexamples showing nonzero elliptic endoscopic
   corrections (`exists_nonzero_endoscopic_correction`) and failure of untwisted conjugation at $p$
   (`exists_untwisted_crystConj_pelContribution_ne`).

## Main declarations

* `NumberTheory.KottwitzShinTrace.PelKottwitzTripleEntry`,
  `NumberTheory.KottwitzShinTrace.pelIsogenyContribution`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace`
* `NumberTheory.KottwitzShinTrace.monoidHomIterate`,
  `NumberTheory.KottwitzShinTrace.PelOrbitalFactor.atDegree`,
  `NumberTheory.KottwitzShinTrace.PelKottwitzTripleEntry.frobIterate`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.matrixSigmaNorm_mul_degree`
* `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_eq_unobstructed_sum`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_add_obstructed_eq_sum`
* `NumberTheory.KottwitzShinTrace.PelKottwitzTripleEntry.gaugeTransform`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_gauge_invariant`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_add_hecke`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_smul_hecke`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_heckeConv_comm`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_heckeCommutator_eq_zero`
* `NumberTheory.KottwitzShinTrace.kappaEndoscopicOrbitalSum`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_eq_endoscopic_sum`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_eq_dominant_add_endoscopic`,
  `NumberTheory.KottwitzShinTrace.kappaEndoscopicOrbitalSum_eq_dominant_of_unobstructed`,
  `NumberTheory.KottwitzShinTrace.kottwitzPelPointTrace_eq_sum_of_unobstructed`
* `NumberTheory.KottwitzShinTrace.splitSymmThreePelFamily`,
  `NumberTheory.KottwitzShinTrace.endoscopicSwapPelFamily`,
  `NumberTheory.KottwitzShinTrace.exists_nonzero_endoscopic_correction`,
  `NumberTheory.KottwitzShinTrace.exists_untwisted_crystConj_pelContribution_ne`
-/

@[expose] public section

namespace NumberTheory.KottwitzShinTrace

/-! ### 1. Parameterized PEL Isogeny Classes and Frobenius-Iterate Scaling -/

/-- A **PEL Kottwitz triple entry** of rank `n` and cohomological obstruction order `m` packages a
polarized abelian-variety Frobenius / Dieudonné parameter `HondaTateTriple R L n`, away-from-`p`
and crystalline finite-quotient Frobenius elements in `G × H`, the global inner-twist Tamagawa
volume weight `centralizerVol`, and the Kottwitz cohomological invariant `obstruction ∈ ZMod m`. -/
structure PelKottwitzTripleEntry (R L G H : Type*) [CommRing R] [CommRing L]
    [Group G] [Fintype G] [Group H] [Fintype H] (n m : ℕ) where
  /-- Polarized abelian-variety Frobenius and Dieudonné parameter `(γ₀, γ, δ)`. -/
  triple : HondaTateTriple R L n
  /-- Group-level prime-to-`p` level-quotient Frobenius element `γ ∈ G`. -/
  awayElem : G
  /-- Group-level crystalline Frobenius element `δ ∈ H`. -/
  crystElem : H
  /-- Kottwitz global inner-twist volume / Tamagawa multiplicity weight `c(γ₀)`. -/
  centralizerVol : ℂ
  /-- Kottwitz cohomological obstruction class `α(γ₀, γ, δ) ∈ ZMod m`. -/
  obstruction : ZMod m

/-- Local orbital-twisted-orbital isogeny contribution `c(γ₀) · NOrb(f^p, γ) · NTOrb(φ_p, δ)`
attached to a `PelKottwitzTripleEntry` under a `PelOrbitalFactor`. -/
noncomputable def pelIsogenyContribution
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (P : PelOrbitalFactor G H) (E : PelKottwitzTripleEntry R L G H n m) : ℂ :=
  P.eval E.centralizerVol E.awayElem E.crystElem

/-- **Kottwitz Character-Filtered PEL Point-Count Trace**: weighted sum over a finite parameter
family `fam` of local PEL orbital contributions filtered by `kottwitzObstructionWeight`. -/
noncomputable def kottwitzPelPointTrace
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) : ℂ :=
  obstructionFilteredSum s m ζ
    (fun i => (fam i).obstruction)
    (fun i => pelIsogenyContribution P (fam i))

/-- Recursive `r`-fold monoid-endomorphism iterate `σ^[r]` packaged as a `MonoidHom`. -/
def monoidHomIterate {M : Type*} [Monoid M] (σ : M →* M) : ℕ → M →* M
  | 0 => MonoidHom.id M
  | r + 1 => σ.comp (monoidHomIterate σ r)

/-- The `0`-fold iterate of `σ` is the identity `MonoidHom`. -/
@[scoped simp]
theorem monoidHomIterate_zero {M : Type*} [Monoid M] (σ : M →* M) :
    monoidHomIterate σ 0 = MonoidHom.id M :=
  rfl

/-- Recursive step for `monoidHomIterate` at `r + 1`. -/
@[scoped simp]
theorem monoidHomIterate_succ {M : Type*} [Monoid M] (σ : M →* M) (r : ℕ) :
    monoidHomIterate σ (r + 1) = σ.comp (monoidHomIterate σ r) :=
  rfl

/-- Evaluating `monoidHomIterate σ r` on `x` agrees with function iteration `(σ^[r]) x`. -/
@[scoped simp]
theorem monoidHomIterate_apply {M : Type*} [Monoid M] (σ : M →* M) (r : ℕ) (x : M) :
    monoidHomIterate σ r x = (σ^[r]) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [monoidHomIterate_succ, MonoidHom.comp_apply, ih, ← Function.iterate_succ_apply' σ r]

/-- The `1`-fold iterate of `σ` equals `σ`. -/
@[scoped simp]
theorem monoidHomIterate_one {M : Type*} [Monoid M] (σ : M →* M) :
    monoidHomIterate σ 1 = σ := by
  ext x
  rw [monoidHomIterate_apply, Function.iterate_one]

/-- Degree-`r` Frobenius scaling of a `PelOrbitalFactor`, replacing `sigmaAtP` by its `r`-fold
iterate `monoidHomIterate P.sigmaAtP r`. -/
def PelOrbitalFactor.atDegree {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (r : ℕ) : PelOrbitalFactor G H :=
  { P with sigmaAtP := monoidHomIterate P.sigmaAtP r }

/-- Degree-`r` Frobenius scaling of a `PelOrbitalFactor` with an explicit degree-`r` parahoric or
Kottwitz twisted test function `φ` at `p`. -/
def PelOrbitalFactor.atDegreeWithTest {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (r : ℕ) (φ : H → ℂ) : PelOrbitalFactor G H :=
  { P with
    sigmaAtP := monoidHomIterate P.sigmaAtP r
    twistedTestAtP := φ }

/-- Degree-`r` Frobenius iterate of a `PelKottwitzTripleEntry` with respect to `σ : H →* H`,
raising `awayElem` to `awayElem ^ r` and replacing `crystElem` by `sigmaNorm σ r crystElem`. -/
def PelKottwitzTripleEntry.frobIterate
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H) (r : ℕ) :
    PelKottwitzTripleEntry R L G H n m :=
  { E with
    awayElem := E.awayElem ^ r
    crystElem := sigmaNorm σ r E.crystElem }

/-- At base degree `r = 1`, `PelOrbitalFactor.atDegree` is the identity. -/
@[scoped simp]
theorem PelOrbitalFactor.atDegree_one {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) :
    P.atDegree 1 = P := by
  cases P
  simp [PelOrbitalFactor.atDegree]

/-- At base degree `r = 1` with `P.twistedTestAtP`, `PelOrbitalFactor.atDegreeWithTest` recovers
`P`. -/
@[scoped simp]
theorem PelOrbitalFactor.atDegreeWithTest_one
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] (P : PelOrbitalFactor G H) :
    P.atDegreeWithTest 1 P.twistedTestAtP = P := by
  cases P
  simp [PelOrbitalFactor.atDegreeWithTest]

/-- At base degree `r = 1`, `PelKottwitzTripleEntry.frobIterate` is the identity. -/
@[scoped simp]
theorem PelKottwitzTripleEntry.frobIterate_one
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H) :
    E.frobIterate σ 1 = E := by
  cases E
  simp [PelKottwitzTripleEntry.frobIterate]

/-- Over `r` multiples of the base Frobenius degree `T.degree`, the crystalline matrix twisted norm
equals the `r`-th matrix power `(matrixSigmaNorm T.frobEnd T.degree T.delta) ^ r`. -/
theorem HondaTateTriple.matrixSigmaNorm_mul_degree
    {R L : Type*} [CommRing R] [CommRing L] {n : ℕ}
    (T : HondaTateTriple R L n) (r : ℕ) :
    matrixSigmaNorm T.frobEnd (r * T.degree) T.delta =
      (matrixSigmaNorm T.frobEnd T.degree T.delta) ^ r := by
  induction r with
  | zero =>
    rw [Nat.zero_mul, matrixSigmaNorm_zero, pow_zero]
  | succ r ih =>
    have hiter : ∀ (k : ℕ) (x : L), (T.frobEnd^[k * T.degree]) x = x := by
      intro k
      induction k with
      | zero =>
        intro x
        rw [Nat.zero_mul, Function.iterate_zero_apply]
      | succ k ihk =>
        intro x
        rw [Nat.succ_mul, Function.iterate_add_apply, T.frobEnd_iter_id, ihk]
    rw [Nat.succ_mul, matrixSigmaNorm_add, ih,
      mapMatrix_iterate_eq_self (hiter r) (matrixSigmaNorm T.frobEnd T.degree T.delta),
      ← pow_succ]

/-- Crystalline matrix twisted-norm power law across `r` base-degree multiples on a
`PelKottwitzTripleEntry`. -/
theorem PelKottwitzTripleEntry.matrixSigmaNorm_mul_degree
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (r : ℕ) :
    matrixSigmaNorm E.triple.frobEnd (r * E.triple.degree) E.triple.delta =
      (matrixSigmaNorm E.triple.frobEnd E.triple.degree E.triple.delta) ^ r := by
  calc
    matrixSigmaNorm E.triple.frobEnd (r * E.triple.degree) E.triple.delta
      = matrixSigmaNorm E.triple.frobEnd (1 * E.triple.degree) E.triple.delta ^ 0 *
          matrixSigmaNorm E.triple.frobEnd (r * E.triple.degree) E.triple.delta := by
            rw [pow_zero, one_mul]
    _ = (matrixSigmaNorm E.triple.frobEnd E.triple.degree E.triple.delta) ^ r := by
          rw [pow_zero, one_mul, E.triple.matrixSigmaNorm_mul_degree r]

/-- Rational-adelic-crystalline trace compatibility on a `PelKottwitzTripleEntry`. -/
theorem PelKottwitzTripleEntry.trace_sigmaNorm_delta
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) :
    (matrixSigmaNorm E.triple.frobEnd E.triple.degree E.triple.delta).trace =
      E.triple.baseEmbed E.triple.gamma0.trace ∧
      E.triple.gamma.trace = E.triple.gamma0.trace :=
  ⟨E.triple.trace_sigmaNorm_delta_eq, E.triple.trace_gamma_eq⟩

/-- Rational-adelic-crystalline determinant compatibility on a `PelKottwitzTripleEntry`. -/
theorem PelKottwitzTripleEntry.det_sigmaNorm_delta
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) :
    (matrixSigmaNorm E.triple.frobEnd E.triple.degree E.triple.delta).det =
      E.triple.baseEmbed E.triple.gamma0.det ∧
      E.triple.gamma.det = E.triple.gamma0.det :=
  ⟨E.triple.det_sigmaNorm_delta_eq, E.triple.det_gamma_eq⟩

/-! ### 2. Kottwitz Unobstructed Fixed-Point Orbital Formula -/

/-- Combined-volume orbital factorization of `pelIsogenyContribution P E` with non-vanishing level
volume product `P.volAwayP * P.volAtP ≠ 0`. -/
theorem pelIsogenyContribution_eq_div_prod
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (P : PelOrbitalFactor G H) (E : PelKottwitzTripleEntry R L G H n m) :
    pelIsogenyContribution P E =
      E.centralizerVol * (P.volAwayP * P.volAtP)⁻¹ *
        (orbitalIntegral P.heckeAwayP E.awayElem *
          twistedOrbitalIntegral P.sigmaAtP P.twistedTestAtP E.crystElem) ∧
      P.volAwayP * P.volAtP ≠ 0 := by
  unfold pelIsogenyContribution
  exact P.eval_eq_div_prod E.centralizerVol E.awayElem E.crystElem

/-- `kottwitzPelPointTrace` over the empty index set vanishes. -/
@[scoped simp]
theorem kottwitzPelPointTrace_empty
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P ∅ fam = 0 := by
  change (∑ i ∈ (∅ : Finset ι),
    kottwitzObstructionWeight m ζ (fam i).obstruction * pelIsogenyContribution P (fam i)) = 0
  exact Finset.sum_empty

/-- Additivity of `kottwitzPelPointTrace` across disjoint parameter index subsets, such as distinct
rational Kottwitz `γ₀`-isogeny strata. -/
theorem kottwitzPelPointTrace_union_disjoint
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P (s₁ ∪ s₂) fam =
      kottwitzPelPointTrace m ζ P s₁ fam + kottwitzPelPointTrace m ζ P s₂ fam := by
  change (∑ i ∈ s₁ ∪ s₂,
      kottwitzObstructionWeight m ζ (fam i).obstruction * pelIsogenyContribution P (fam i)) =
    (∑ i ∈ s₁,
      kottwitzObstructionWeight m ζ (fam i).obstruction * pelIsogenyContribution P (fam i)) +
    (∑ i ∈ s₂,
      kottwitzObstructionWeight m ζ (fam i).obstruction * pelIsogenyContribution P (fam i))
  exact Finset.sum_union hdisj

/-- Character-orthogonality reduction of `kottwitzPelPointTrace` to unobstructed triples
(`(fam i).obstruction = 0`) when `ζ` is a primitive `m`-th root of unity. -/
theorem kottwitzPelPointTrace_eq_sum_filter
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (P : PelOrbitalFactor G H) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P s fam =
      ∑ i ∈ s with (fam i).obstruction = 0, pelIsogenyContribution P (fam i) := by
  unfold kottwitzPelPointTrace
  rw [obstructionFilteredSum_eq_sum_filter s m hζ]

/-- **Theorem 1 (Kottwitz Unobstructed Fixed-Point Orbital Formula)**: for any primitive `m`-th
root of unity `ζ`, `kottwitzPelPointTrace m ζ P s fam` equals the sum over unobstructed Kottwitz
triples (`(fam i).obstruction = 0`) of factored orbital and `σ_p`-twisted orbital integrals divided
by the nonzero level volume product `P.volAwayP * P.volAtP ≠ 0`. -/
theorem kottwitzPelPointTrace_eq_unobstructed_sum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (P : PelOrbitalFactor G H) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P s fam =
      (∑ i ∈ s with (fam i).obstruction = 0,
        (fam i).centralizerVol * (P.volAwayP * P.volAtP)⁻¹ *
          (orbitalIntegral P.heckeAwayP (fam i).awayElem *
            twistedOrbitalIntegral P.sigmaAtP P.twistedTestAtP (fam i).crystElem)) ∧
      P.volAwayP * P.volAtP ≠ 0 := by
  refine ⟨?_, mul_ne_zero P.volAwayP_ne_zero P.volAtP_ne_zero⟩
  rw [kottwitzPelPointTrace_eq_sum_filter m hζ P s fam]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (pelIsogenyContribution_eq_div_prod P (fam i)).1

/-- **Hasse-Principle Obstruction Defect Decomposition**: for a primitive `m`-th root of unity `ζ`,
the naive unfiltered Hasse-principle sum equals `kottwitzPelPointTrace` plus the sum over
cohomologically obstructed triples (`(fam i).obstruction ≠ 0`). -/
theorem kottwitzPelPointTrace_add_obstructed_eq_sum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (P : PelOrbitalFactor G H) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P s fam +
      (∑ i ∈ s with (fam i).obstruction ≠ 0, pelIsogenyContribution P (fam i)) =
      ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
  rw [kottwitzPelPointTrace_eq_sum_filter m hζ P s fam]
  exact Finset.sum_filter_add_sum_filter_not s (fun i => (fam i).obstruction = 0)
    (fun i => pelIsogenyContribution P (fam i))

/-! ### 3. Simultaneous Adelic-Crystalline Gauge and Hecke Cocenter Invariance -/

/-- Simultaneous adelic-crystalline gauge transformation on `PelKottwitzTripleEntry`: acts on the
matrix parameter `triple` via `HondaTateTriple.conjBy hMat gMat`, conjugates `awayElem` by `hGrp`,
`σ`-conjugates `crystElem` by `gGrp`, and preserves `centralizerVol` and `obstruction`. -/
def PelKottwitzTripleEntry.gaugeTransform
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H)
    (hMat : (Matrix (Fin n) (Fin n) R)ˣ) (gMat : (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : G) (gGrp : H) : PelKottwitzTripleEntry R L G H n m where
  triple := E.triple.conjBy hMat gMat
  awayElem := hGrp⁻¹ * E.awayElem * hGrp
  crystElem := gGrp⁻¹ * E.crystElem * σ gGrp
  centralizerVol := E.centralizerVol
  obstruction := E.obstruction

/-- Identity right-action law for `PelKottwitzTripleEntry.gaugeTransform`. -/
@[scoped simp]
theorem PelKottwitzTripleEntry.gaugeTransform_one
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H) :
    E.gaugeTransform σ 1 1 1 1 = E := by
  cases E
  simp [PelKottwitzTripleEntry.gaugeTransform, HondaTateTriple.conjBy_one]

/-- Multiplicative composition right-action law for `PelKottwitzTripleEntry.gaugeTransform`. -/
theorem PelKottwitzTripleEntry.gaugeTransform_mul
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H)
    (hMat₁ hMat₂ : (Matrix (Fin n) (Fin n) R)ˣ) (gMat₁ gMat₂ : (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp₁ hGrp₂ : G) (gGrp₁ gGrp₂ : H) :
    (E.gaugeTransform σ hMat₁ gMat₁ hGrp₁ gGrp₁).gaugeTransform σ hMat₂ gMat₂ hGrp₂ gGrp₂ =
      E.gaugeTransform σ (hMat₁ * hMat₂) (gMat₁ * gMat₂) (hGrp₁ * hGrp₂) (gGrp₁ * gGrp₂) := by
  cases E
  simp only [PelKottwitzTripleEntry.gaugeTransform, HondaTateTriple.conjBy_mul, mul_inv_rev,
    map_mul, mul_assoc]

/-- `PelKottwitzTripleEntry.gaugeTransform` preserves the rational characteristic polynomial,
adelic characteristic polynomial, trace, determinant, and crystalline `σ`-twisted norm trace. -/
theorem PelKottwitzTripleEntry.gaugeTransform_spectral_invariants
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (E : PelKottwitzTripleEntry R L G H n m) (σ : H →* H)
    (hMat : (Matrix (Fin n) (Fin n) R)ˣ) (gMat : (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : G) (gGrp : H) :
    (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.gamma0.charpoly =
        E.triple.gamma0.charpoly ∧
      (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.gamma.charpoly =
        E.triple.gamma0.charpoly ∧
      (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.gamma.trace =
        E.triple.gamma0.trace ∧
      (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.gamma.det =
        E.triple.gamma0.det ∧
      (matrixSigmaNorm (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.frobEnd
        (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.degree
        (E.gaugeTransform σ hMat gMat hGrp gGrp).triple.delta).trace =
        E.triple.baseEmbed E.triple.gamma0.trace := by
  let E' := E.gaugeTransform σ hMat gMat hGrp gGrp
  have hγ0 : E'.triple.gamma0 = E.triple.gamma0 := rfl
  refine ⟨congrArg Matrix.charpoly hγ0, ?_, ?_, ?_, ?_⟩
  · rw [E'.triple.charpoly_gamma, hγ0]
  · rw [E'.triple.trace_gamma_eq, hγ0]
  · rw [E'.triple.det_gamma_eq, hγ0]
  · rw [E'.triple.trace_sigmaNorm_delta_eq]
    exact rfl

/-- Pointwise invariance of `pelIsogenyContribution` under `PelKottwitzTripleEntry.gaugeTransform`
with respect to `P.sigmaAtP`. -/
theorem pelIsogenyContribution_gaugeTransform
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (P : PelOrbitalFactor G H) (E : PelKottwitzTripleEntry R L G H n m)
    (hMat : (Matrix (Fin n) (Fin n) R)ˣ) (gMat : (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : G) (gGrp : H) :
    pelIsogenyContribution P (E.gaugeTransform P.sigmaAtP hMat gMat hGrp gGrp) =
      pelIsogenyContribution P E := by
  unfold pelIsogenyContribution PelKottwitzTripleEntry.gaugeTransform
  exact P.eval_conj_sigmaConj E.centralizerVol E.awayElem hGrp E.crystElem gGrp

/-- Exact equivariance of `r`-fold Frobenius iteration `frobIterate` under `gaugeTransform`:
iterating Frobenius on a `σ_p`-gauge-transformed entry equals `(P.atDegree r)`-gauge-transforming
the `r`-fold Frobenius iterate. -/
theorem PelKottwitzTripleEntry.frobIterate_gaugeTransform
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n m : ℕ} (P : PelOrbitalFactor G H) (E : PelKottwitzTripleEntry R L G H n m)
    (hMat : (Matrix (Fin n) (Fin n) R)ˣ) (gMat : (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : G) (gGrp : H) (r : ℕ) :
    (E.gaugeTransform P.sigmaAtP hMat gMat hGrp gGrp).frobIterate P.sigmaAtP r =
      (E.frobIterate P.sigmaAtP r).gaugeTransform (P.atDegree r).sigmaAtP
        hMat gMat hGrp gGrp := by
  have hpow : (hGrp⁻¹ * E.awayElem * hGrp) ^ r = hGrp⁻¹ * E.awayElem ^ r * hGrp := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      group
  have hnorm :
      sigmaNorm P.sigmaAtP r (gGrp⁻¹ * E.crystElem * P.sigmaAtP gGrp) =
        gGrp⁻¹ * sigmaNorm P.sigmaAtP r E.crystElem * (P.atDegree r).sigmaAtP gGrp := by
    rw [sigmaNorm_eq_of_twisted_conj P.sigmaAtP r rfl]
    unfold PelOrbitalFactor.atDegree
    rw [monoidHomIterate_apply]
  unfold PelKottwitzTripleEntry.frobIterate PelKottwitzTripleEntry.gaugeTransform
  rw [hpow, hnorm]

/-- **Theorem 2a (Simultaneous Adelic-Crystalline Gauge Invariance)**: `kottwitzPelPointTrace` is
unchanged when every entry `fam i` undergoes an independent `(hMat i, gMat i, hGrp i, gGrp i)`
gauge transformation. -/
theorem kottwitzPelPointTrace_gauge_invariant
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H) :
    kottwitzPelPointTrace m ζ P s
      (fun i => (fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)) =
      kottwitzPelPointTrace m ζ P s fam := by
  let fam' := fun i => (fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)
  change (∑ i ∈ s,
      kottwitzObstructionWeight m ζ (fam' i).obstruction * pelIsogenyContribution P (fam' i)) =
    ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction * pelIsogenyContribution P (fam i)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [fam']
  rw [pelIsogenyContribution_gaugeTransform P (fam i) (hMat i) (gMat i) (hGrp i) (gGrp i)]
  rfl

/-- Gauge invariance of the degree-`r` Frobenius-iterated point-count trace across all `r : ℕ`. -/
theorem kottwitzPelPointTrace_atDegree_gauge_invariant
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H) (r : ℕ) :
    kottwitzPelPointTrace m ζ (P.atDegree r) s
      (fun i => ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) =
      kottwitzPelPointTrace m ζ (P.atDegree r) s
        (fun i => (fam i).frobIterate P.sigmaAtP r) := by
  have hfun :
      (fun i => ((fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)).frobIterate
        P.sigmaAtP r) =
      (fun i => ((fam i).frobIterate P.sigmaAtP r).gaugeTransform (P.atDegree r).sigmaAtP
        (hMat i) (gMat i) (hGrp i) (gGrp i)) := by
    funext i
    exact (fam i).frobIterate_gaugeTransform P (hMat i) (gMat i) (hGrp i) (gGrp i) r
  rw [hfun]
  exact kottwitzPelPointTrace_gauge_invariant m ζ (P.atDegree r) s
    (fun i => (fam i).frobIterate P.sigmaAtP r) hMat gMat hGrp gGrp

/-- Additivity of `kottwitzPelPointTrace` in the away-from-`p` Hecke test function `f₁ + f₂`. -/
theorem kottwitzPelPointTrace_add_hecke
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with heckeAwayP := f₁ + f₂ } s fam =
      kottwitzPelPointTrace m ζ { P with heckeAwayP := f₁ } s fam +
        kottwitzPelPointTrace m ζ { P with heckeAwayP := f₂ } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  rw [hDef, hDef, hDef, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_add_heckeAwayP f₁ f₂, mul_add]

/-- Subtraction linearity of `kottwitzPelPointTrace` in the away-from-`p` Hecke test function. -/
theorem kottwitzPelPointTrace_sub_hecke
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with heckeAwayP := f₁ - f₂ } s fam =
      kottwitzPelPointTrace m ζ { P with heckeAwayP := f₁ } s fam -
        kottwitzPelPointTrace m ζ { P with heckeAwayP := f₂ } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  have hsub : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by
    funext x
    simp [sub_eq_add_neg]
  rw [hsub, kottwitzPelPointTrace_add_hecke, hDef, hDef, hDef]
  have hneg :
      (∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
        ({ P with heckeAwayP := (-1 : ℂ) • f₂ } : PelOrbitalFactor G H).eval
          (fam i).centralizerVol (fam i).awayElem (fam i).crystElem) =
      -(∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
        ({ P with heckeAwayP := f₂ } : PelOrbitalFactor G H).eval
          (fam i).centralizerVol (fam i).awayElem (fam i).crystElem) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.eval_smul_heckeAwayP (-1 : ℂ) f₂]
    ring
  rw [hneg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `kottwitzPelPointTrace` in the away-from-`p` Hecke test
function. -/
theorem kottwitzPelPointTrace_smul_hecke
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (c : ℂ) (f : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with heckeAwayP := c • f } s fam =
      c * kottwitzPelPointTrace m ζ { P with heckeAwayP := f } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  rw [hDef, hDef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_smul_heckeAwayP c f]
  ring

/-- Additivity of `kottwitzPelPointTrace` in the at-`p` twisted test function `φ₁ + φ₂`. -/
theorem kottwitzPelPointTrace_add_twistedTest
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (φ₁ φ₂ : H → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with twistedTestAtP := φ₁ + φ₂ } s fam =
      kottwitzPelPointTrace m ζ { P with twistedTestAtP := φ₁ } s fam +
        kottwitzPelPointTrace m ζ { P with twistedTestAtP := φ₂ } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  rw [hDef, hDef, hDef, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_add_twistedTestAtP φ₁ φ₂, mul_add]

/-- Complex scalar homogeneity of `kottwitzPelPointTrace` in the at-`p` twisted test function. -/
theorem kottwitzPelPointTrace_smul_twistedTest
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (c : ℂ) (φ : H → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with twistedTestAtP := c • φ } s fam =
      c * kottwitzPelPointTrace m ζ { P with twistedTestAtP := φ } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  rw [hDef, hDef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_smul_twistedTestAtP c φ]
  ring

/-- **Theorem 2b (Hecke Cocenter Commutativity)**: `kottwitzPelPointTrace` is invariant under
swapping away-from-`p` Hecke convolution factors `heckeConv f₁ f₂` and `heckeConv f₂ f₁`. -/
theorem kottwitzPelPointTrace_heckeConv_comm
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ { P with heckeAwayP := heckeConv f₁ f₂ } s fam =
      kottwitzPelPointTrace m ζ { P with heckeAwayP := heckeConv f₂ f₁ } s fam := by
  have hDef : ∀ Q : PelOrbitalFactor G H,
      kottwitzPelPointTrace m ζ Q s fam =
        ∑ i ∈ s, kottwitzObstructionWeight m ζ (fam i).obstruction *
          Q.eval (fam i).centralizerVol (fam i).awayElem (fam i).crystElem := fun _ => rfl
  rw [hDef, hDef]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_heckeConv_comm f₁ f₂]

/-- **Hecke Cocenter Commutator Vanishing**: `kottwitzPelPointTrace` vanishes identically on every
away-from-`p` Hecke commutator `heckeConv f₁ f₂ - heckeConv f₂ f₁`. -/
theorem kottwitzPelPointTrace_heckeCommutator_eq_zero
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ
      { P with heckeAwayP := heckeConv f₁ f₂ - heckeConv f₂ f₁ } s fam = 0 := by
  rw [kottwitzPelPointTrace_sub_hecke, kottwitzPelPointTrace_heckeConv_comm, sub_self]

/-! ### 4. Endoscopic `κ`-Orbital Fourier Stabilization and Type-A Unitary Collapse -/

/-- **Endoscopic `κ`-Orbital Sum**: Fourier character mode `k ∈ ZMod m` weighting each PEL isogeny
contribution `pelIsogenyContribution P (fam i)` by `ζ ^ (k.val * (fam i).obstruction.val)`. -/
noncomputable def kappaEndoscopicOrbitalSum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) (k : ZMod m) : ℂ :=
  ∑ i ∈ s, ζ ^ (k.val * (fam i).obstruction.val) * pelIsogenyContribution P (fam i)

/-- At the dominant trivial character `k = 0`, `kappaEndoscopicOrbitalSum` equals the unfiltered
sum of local PEL orbital contributions. -/
@[scoped simp]
theorem kappaEndoscopicOrbitalSum_zero
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kappaEndoscopicOrbitalSum m ζ P s fam 0 = ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
  unfold kappaEndoscopicOrbitalSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZMod.val_zero, zero_mul, pow_zero, one_mul]

/-- Every endoscopic mode `kappaEndoscopicOrbitalSum m ζ P s fam k` is invariant under simultaneous
adelic-crystalline gauge transformations. -/
theorem kappaEndoscopicOrbitalSum_gauge_invariant
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hMat : ι → (Matrix (Fin n) (Fin n) R)ˣ) (gMat : ι → (Matrix (Fin n) (Fin n) L)ˣ)
    (hGrp : ι → G) (gGrp : ι → H) (k : ZMod m) :
    kappaEndoscopicOrbitalSum m ζ P s
      (fun i => (fam i).gaugeTransform P.sigmaAtP (hMat i) (gMat i) (hGrp i) (gGrp i)) k =
      kappaEndoscopicOrbitalSum m ζ P s fam k := by
  unfold kappaEndoscopicOrbitalSum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [pelIsogenyContribution_gaugeTransform P (fam i) (hMat i) (gMat i) (hGrp i) (gGrp i)]
  rfl

/-- Every endoscopic mode `kappaEndoscopicOrbitalSum m ζ P s fam k` is invariant under swapping
away-from-`p` Hecke convolution factors. -/
theorem kappaEndoscopicOrbitalSum_heckeConv_comm
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H)
    (f₁ f₂ : G → ℂ) {ι : Type*} (s : Finset ι)
    (fam : ι → PelKottwitzTripleEntry R L G H n m) (k : ZMod m) :
    kappaEndoscopicOrbitalSum m ζ { P with heckeAwayP := heckeConv f₁ f₂ } s fam k =
      kappaEndoscopicOrbitalSum m ζ { P with heckeAwayP := heckeConv f₂ f₁ } s fam k := by
  unfold kappaEndoscopicOrbitalSum pelIsogenyContribution
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.eval_heckeConv_comm f₁ f₂]

/-- **Theorem 3a (Endoscopic `κ`-Orbital Fourier Stabilization)**: Fubini interchange identifies
`kottwitzPelPointTrace` with the normalized average `(m : ℂ)⁻¹ * ∑_{k : ZMod m}` of endoscopic
`κ`-orbital sums. -/
theorem kottwitzPelPointTrace_eq_endoscopic_sum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P s fam =
      (m : ℂ)⁻¹ * ∑ k : ZMod m, kappaEndoscopicOrbitalSum m ζ P s fam k := by
  unfold kappaEndoscopicOrbitalSum
  change
    (∑ i ∈ s, ((m : ℂ)⁻¹ * ∑ k : ZMod m, ζ ^ (k.val * (fam i).obstruction.val)) *
      pelIsogenyContribution P (fam i)) =
      (m : ℂ)⁻¹ * ∑ k : ZMod m, ∑ i ∈ s,
        ζ ^ (k.val * (fam i).obstruction.val) * pelIsogenyContribution P (fam i)
  calc
    (∑ i ∈ s, ((m : ℂ)⁻¹ * ∑ k : ZMod m, ζ ^ (k.val * (fam i).obstruction.val)) *
        pelIsogenyContribution P (fam i))
      = ∑ i ∈ s, (m : ℂ)⁻¹ * (∑ k : ZMod m,
          ζ ^ (k.val * (fam i).obstruction.val) * pelIsogenyContribution P (fam i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_assoc, Finset.sum_mul]
    _ = (m : ℂ)⁻¹ * ∑ i ∈ s, ∑ k : ZMod m,
          ζ ^ (k.val * (fam i).obstruction.val) * pelIsogenyContribution P (fam i) := by
            rw [← Finset.mul_sum]
    _ = (m : ℂ)⁻¹ * ∑ k : ZMod m, ∑ i ∈ s,
          ζ ^ (k.val * (fam i).obstruction.val) * pelIsogenyContribution P (fam i) := by
            rw [Finset.sum_comm]

/-- **Theorem 3b (Dominant Group plus Proper Elliptic Endoscopic Decomposition)**: isolates the
dominant `k = 0` pseudo-stabilized term from the nontrivial elliptic endoscopic modes `k ≠ 0`. -/
theorem kottwitzPelPointTrace_eq_dominant_add_endoscopic
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m) :
    kottwitzPelPointTrace m ζ P s fam =
      (m : ℂ)⁻¹ * (∑ i ∈ s, pelIsogenyContribution P (fam i)) +
        (m : ℂ)⁻¹ *
          (∑ k ∈ Finset.univ.filter (· ≠ (0 : ZMod m)),
            kappaEndoscopicOrbitalSum m ζ P s fam k) := by
  rw [kottwitzPelPointTrace_eq_endoscopic_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (ZMod m)) (fun k : ZMod m => k = 0)
    (kappaEndoscopicOrbitalSum m ζ P s fam)
  have hzero_part :
      (∑ k ∈ Finset.univ.filter (fun k : ZMod m => k = 0),
        kappaEndoscopicOrbitalSum m ζ P s fam k) =
      ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
    rw [Finset.sum_eq_single 0]
    · exact kappaEndoscopicOrbitalSum_zero m ζ P s fam
    · intro k hk hne
      exact False.elim (hne (Finset.mem_filter.mp hk).2)
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩))
  rw [← hsplit, hzero_part, mul_add]

/-- **Theorem 3c (Kottwitz §19 Type-A Unitary Mode Collapse)**: when every candidate triple in `s`
has trivial Kottwitz invariant `(fam i).obstruction = 0`, every endoscopic mode `k : ZMod m`
coincides with the dominant `k = 0` orbital sum. -/
theorem kappaEndoscopicOrbitalSum_eq_dominant_of_unobstructed
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hunobs : ∀ i ∈ s, (fam i).obstruction = 0) (k : ZMod m) :
    kappaEndoscopicOrbitalSum m ζ P s fam k =
      kappaEndoscopicOrbitalSum m ζ P s fam 0 := by
  rw [kappaEndoscopicOrbitalSum_zero]
  unfold kappaEndoscopicOrbitalSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hunobs i hi, ZMod.val_zero, mul_zero, pow_zero, one_mul]

/-- **Kottwitz §19 Type-A Unitary Point-Trace Collapse**: when every candidate triple in `s` has
trivial obstruction `(fam i).obstruction = 0`, all `m` endoscopic modes add constructively and
`kottwitzPelPointTrace` collapses directly to `∑ i ∈ s, pelIsogenyContribution P (fam i)`. -/
theorem kottwitzPelPointTrace_eq_sum_of_unobstructed
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (m : ℕ) [NeZero m] (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n m)
    (hunobs : ∀ i ∈ s, (fam i).obstruction = 0) :
    kottwitzPelPointTrace m ζ P s fam = ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [kottwitzPelPointTrace_eq_endoscopic_sum]
  have hconst :
      (∑ k : ZMod m, kappaEndoscopicOrbitalSum m ζ P s fam k) =
        (m : ℂ) * ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
    calc
      (∑ k : ZMod m, kappaEndoscopicOrbitalSum m ζ P s fam k)
        = ∑ _k : ZMod m, ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [kappaEndoscopicOrbitalSum_eq_dominant_of_unobstructed m ζ P s fam hunobs k,
              kappaEndoscopicOrbitalSum_zero]
      _ = (m : ℂ) * ∑ i ∈ s, pelIsogenyContribution P (fam i) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hconst, inv_mul_cancel_left₀ hm]

/-- Unconditional Hasse-principle collapse at `m = 1` (`|𝔎(I₀/ℚ)| = 1`), where `ZMod 1` has no
nontrivial endoscopic characters. -/
theorem kottwitzPelPointTrace_one_eq_sum
    {R L G H : Type*} [CommRing R] [CommRing L] [Group G] [Fintype G] [Group H] [Fintype H]
    {n : ℕ} (ζ : ℂ) (P : PelOrbitalFactor G H) {ι : Type*}
    (s : Finset ι) (fam : ι → PelKottwitzTripleEntry R L G H n 1) :
    kottwitzPelPointTrace 1 ζ P s fam = ∑ i ∈ s, pelIsogenyContribution P (fam i) :=
  kottwitzPelPointTrace_eq_sum_of_unobstructed 1 ζ P s fam fun i _ =>
    Subsingleton.elim (fam i).obstruction 0

/-! ### 5. Concrete `0`-Axiom PEL Point-Count Producers and Sharpness Counterexamples -/

/-- **Concrete Producer 1 (`splitSymmThreePelFamily`)**: explicit `2`-class unobstructed PEL family
on `G = H = Equiv.Perm (Fin 3)` combining `diagonalSplitTriple` and `symmThreeOrbitalFactor` (one
transposition isogeny class contributing `1`, one `3`-cycle isogeny class contributing `0`). -/
def splitSymmThreePelFamily :
    Fin 2 →
      PelKottwitzTripleEntry ℤ ℤ (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) 2 1
  | ⟨0, _⟩ =>
    { triple := diagonalSplitTriple
      awayElem := Equiv.swap 0 1
      crystElem := Equiv.swap 1 2
      centralizerVol := 3
      obstruction := 0 }
  | ⟨1, _⟩ =>
    { triple := diagonalSplitTriple
      awayElem := Equiv.swap 0 1 * Equiv.swap 1 2
      crystElem := Equiv.swap 0 1
      centralizerVol := 3
      obstruction := 0 }

/-- The transposition class `0` in `splitSymmThreePelFamily` contributes `1`. -/
theorem splitSymmThreePelFamily_contrib_zero :
    pelIsogenyContribution symmThreeOrbitalFactor (splitSymmThreePelFamily 0) = 1 :=
  symmThreeOrbitalFactor_eval_transpositions

/-- The `3`-cycle class `1` in `splitSymmThreePelFamily` contributes `0`. -/
theorem splitSymmThreePelFamily_contrib_one :
    pelIsogenyContribution symmThreeOrbitalFactor (splitSymmThreePelFamily 1) = 0 :=
  symmThreeOrbitalFactor_eval_threeCycle_left

/-- Exact evaluation `kottwitzPelPointTrace = 1` for `splitSymmThreePelFamily`. -/
theorem kottwitzPelPointTrace_splitSymmThreePelFamily :
    kottwitzPelPointTrace 1 1 symmThreeOrbitalFactor Finset.univ splitSymmThreePelFamily = 1 := by
  rw [kottwitzPelPointTrace_one_eq_sum, Fin.sum_univ_two,
    splitSymmThreePelFamily_contrib_zero, splitSymmThreePelFamily_contrib_one, add_zero]

/-- **Concrete Producer 2 (`endoscopicSwapPelFamily`)**: explicit `m = 2` quadratic-involution PEL
family combining `swappedInvolutionTriple` and `swapProductOrbitalFactor` with locally
`σ_p`-conjugate crystalline representatives `(swap 0 1, 1)` and `(1, swap 0 1)` and Kottwitz
obstructions `![0, 1]`. -/
def endoscopicSwapPelFamily :
    Fin 2 →
      PelKottwitzTripleEntry ℤ (ℤ × ℤ)
        (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 2 2
  | ⟨0, _⟩ =>
    { triple := swappedInvolutionTriple
      awayElem := Multiplicative.ofAdd (1 : ZMod 3)
      crystElem := (Equiv.swap 0 1, 1)
      centralizerVol := 2
      obstruction := 0 }
  | ⟨1, _⟩ =>
    { triple := swappedInvolutionTriple
      awayElem := Multiplicative.ofAdd (1 : ZMod 3)
      crystElem := (1, Equiv.swap 0 1)
      centralizerVol := 2
      obstruction := 1 }

/-- The obstructions of `endoscopicSwapPelFamily` are `![0, 1]`. -/
theorem endoscopicSwapPelFamily_obstruction (i : Fin 2) :
    (endoscopicSwapPelFamily i).obstruction = ![0, 1] i := by
  fin_cases i
  · rfl
  · rfl

/-- Both entries of `endoscopicSwapPelFamily` lie in the same local `σ_p`-conjugacy packet and have
local orbital contribution `1`. -/
theorem endoscopicSwapPelFamily_contrib (i : Fin 2) :
    pelIsogenyContribution swapProductOrbitalFactor (endoscopicSwapPelFamily i) = 1 := by
  fin_cases i
  · exact swapProductOrbitalFactor_eval_nonzero
  · unfold pelIsogenyContribution endoscopicSwapPelFamily
    have hsigma :
        ((1 : Equiv.Perm (Fin 2)), Equiv.swap (0 : Fin 2) 1) =
          (Equiv.swap (0 : Fin 2) 1, (1 : Equiv.Perm (Fin 2)))⁻¹ *
            (Equiv.swap 0 1, 1) *
            swapProductOrbitalFactor.sigmaAtP (Equiv.swap 0 1, 1) := by
      decide
    have hinv := swapProductOrbitalFactor.eval_conj_sigmaConj 2
      (Multiplicative.ofAdd (1 : ZMod 3)) 1
      (Equiv.swap 0 1, 1) (Equiv.swap 0 1, 1)
    simp only [inv_one, one_mul, mul_one] at hinv
    rw [hsigma, hinv]
    exact swapProductOrbitalFactor_eval_nonzero

/-- At the dominant character `k = 0`, `endoscopicSwapPelFamily` has endoscopic orbital sum `2`. -/
theorem kappaEndoscopicOrbitalSum_endoscopicSwap_zero :
    kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
      Finset.univ endoscopicSwapPelFamily 0 = 2 := by
  rw [kappaEndoscopicOrbitalSum_zero, Fin.sum_univ_two,
    endoscopicSwapPelFamily_contrib 0, endoscopicSwapPelFamily_contrib 1]
  norm_num

/-- At the elliptic endoscopic character `k = 1`, `endoscopicSwapPelFamily` has endoscopic orbital
sum `0`. -/
theorem kappaEndoscopicOrbitalSum_endoscopicSwap_one :
    kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
      Finset.univ endoscopicSwapPelFamily 1 = 0 := by
  unfold kappaEndoscopicOrbitalSum
  rw [Fin.sum_univ_two, endoscopicSwapPelFamily_contrib 0, endoscopicSwapPelFamily_contrib 1]
  have hv0 : (endoscopicSwapPelFamily 0).obstruction.val = 0 := rfl
  have hv1 : (endoscopicSwapPelFamily 1).obstruction.val = 1 := by decide
  have hk1 : (1 : ZMod 2).val = 1 := by decide
  rw [hv0, hv1, hk1]
  norm_num

/-- Stabilized point-count trace evaluation `kottwitzPelPointTrace = 1` for
`endoscopicSwapPelFamily` at `m = 2`, `ζ = -1`. -/
theorem kottwitzPelPointTrace_endoscopicSwapPelFamily :
    kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor
      Finset.univ endoscopicSwapPelFamily = 1 := by
  rw [kottwitzPelPointTrace_eq_endoscopic_sum]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum :
      (∑ k : ZMod 2,
        kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
          Finset.univ endoscopicSwapPelFamily k) = 2 := by
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      kappaEndoscopicOrbitalSum_endoscopicSwap_zero,
      kappaEndoscopicOrbitalSum_endoscopicSwap_one, add_zero]
  rw [hsum]
  norm_num

/-- Asymmetric `m = 2` quadratic-involution PEL family with weights `4` and `2` and obstructions
`![0, 1]`, exhibiting a non-vanishing elliptic `k = 1` endoscopic correction. -/
def skewEndoscopicSwapPelFamily :
    Fin 2 →
      PelKottwitzTripleEntry ℤ (ℤ × ℤ)
        (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 2 2
  | ⟨0, _⟩ => { endoscopicSwapPelFamily 0 with centralizerVol := 4 }
  | ⟨1, _⟩ => endoscopicSwapPelFamily 1

/-- **Sharpness Counterexample 1 (`exists_nonzero_endoscopic_correction`)**: explicit `m = 2` PEL
family where the `k = 1` elliptic endoscopic sum is nonzero (`= 1`), causing the stabilized
`kottwitzPelPointTrace` (`= 2`) to differ strictly from both the dominant `k = 0` pseudo-stabilized
term (`= 3 / 2`) and the naive unfiltered sum (`= 3`). -/
theorem exists_nonzero_endoscopic_correction :
    ∃ fam : Fin 2 →
        PelKottwitzTripleEntry ℤ (ℤ × ℤ)
          (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) 2 2,
      kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 1 = 1 ∧
      kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 1 ≠ 0 ∧
      (2 : ℂ)⁻¹ *
        kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 0 = 3 / 2 ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)),
        pelIsogenyContribution swapProductOrbitalFactor (fam i)) = 3 ∧
      kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor Finset.univ fam = 2 ∧
      kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor Finset.univ fam ≠
        (2 : ℂ)⁻¹ *
          kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor Finset.univ fam 0 ∧
      kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor Finset.univ fam ≠
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          pelIsogenyContribution swapProductOrbitalFactor (fam i) := by
  refine ⟨skewEndoscopicSwapPelFamily, ?_⟩
  have hc0 : pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 0) =
      2 := by
    have hlin :
        pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 0) =
          2 * pelIsogenyContribution swapProductOrbitalFactor (endoscopicSwapPelFamily 0) := by
      rw [(pelIsogenyContribution_eq_div_prod swapProductOrbitalFactor
            (skewEndoscopicSwapPelFamily 0)).1,
        (pelIsogenyContribution_eq_div_prod swapProductOrbitalFactor
          (endoscopicSwapPelFamily 0)).1]
      unfold skewEndoscopicSwapPelFamily endoscopicSwapPelFamily
      dsimp only
      ring
    rw [hlin, endoscopicSwapPelFamily_contrib 0, mul_one]
  have hc1 : pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily 1) =
      1 := endoscopicSwapPelFamily_contrib 1
  have hnaive :
      (∑ i ∈ (Finset.univ : Finset (Fin 2)),
        pelIsogenyContribution swapProductOrbitalFactor (skewEndoscopicSwapPelFamily i)) = 3 := by
    rw [Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hk0 :
      kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
        Finset.univ skewEndoscopicSwapPelFamily 0 = 3 := by
    rw [kappaEndoscopicOrbitalSum_zero, hnaive]
  have hk1 :
      kappaEndoscopicOrbitalSum 2 (-1) swapProductOrbitalFactor
        Finset.univ skewEndoscopicSwapPelFamily 1 = 1 := by
    unfold kappaEndoscopicOrbitalSum
    rw [Fin.sum_univ_two, hc0, hc1]
    have hv0 : (skewEndoscopicSwapPelFamily 0).obstruction.val = 0 := rfl
    have hv1 : (skewEndoscopicSwapPelFamily 1).obstruction.val = 1 := by decide
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    rw [hv0, hv1, hval1]
    norm_num
  have htrace :
      kottwitzPelPointTrace 2 (-1) swapProductOrbitalFactor
        Finset.univ skewEndoscopicSwapPelFamily = 2 := by
    rw [kottwitzPelPointTrace_eq_sum_filter 2 isPrimitiveRoot_neg_one_complex,
      Finset.sum_filter, Fin.sum_univ_two, hc0, hc1]
    have hob0 : (skewEndoscopicSwapPelFamily 0).obstruction = 0 := rfl
    have hob1 : (skewEndoscopicSwapPelFamily 1).obstruction ≠ 0 := by decide
    simp [hob0, hob1]
  refine ⟨hk1, ?_, ?_, hnaive, htrace, ?_, ?_⟩
  · rw [hk1]
    exact one_ne_zero
  · rw [hk0]
    norm_num
  · rw [htrace, hk0]
    norm_num
  · rw [htrace, hnaive]
    norm_num

/-- Non-abelian $S_3$ `PelOrbitalFactor` with nontrivial inner-conjugation Frobenius twist
`innerConjMonoidHom (Equiv.swap 0 1)` at `p`. -/
noncomputable def innerConjSymmThreeOrbitalFactor :
    PelOrbitalFactor (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) where
  volAwayP := 2
  volAwayP_ne_zero := by norm_num
  volAtP := 6
  volAtP_ne_zero := by norm_num
  sigmaAtP := innerConjMonoidHom (Equiv.swap 0 1)
  heckeAwayP := cosetIndicator (Equiv.swap 0 1)
  twistedTestAtP := cosetIndicator (Equiv.swap 0 1)

/-- **Sharpness Counterexample 2 (`exists_untwisted_crystConj_pelContribution_ne`)**: when
`P.sigmaAtP ≠ id`, untwisted conjugation `g⁻¹ * E.crystElem * g` at `p` fails to preserve
`pelIsogenyContribution` (`0 ≠ 1`), demonstrating the necessity of `σ_p`-twisted conjugation in
`pelIsogenyContribution_gaugeTransform`. -/
theorem exists_untwisted_crystConj_pelContribution_ne :
    ∃ (P : PelOrbitalFactor (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))
      (E : PelKottwitzTripleEntry ℤ ℤ (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) 2 1)
      (g : Equiv.Perm (Fin 3)),
      P.sigmaAtP ≠ MonoidHom.id (Equiv.Perm (Fin 3)) ∧
      pelIsogenyContribution P E = 1 ∧
      pelIsogenyContribution P { E with crystElem := g⁻¹ * E.crystElem * g } = 0 ∧
      pelIsogenyContribution P { E with crystElem := g⁻¹ * E.crystElem * g } ≠
        pelIsogenyContribution P E := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let E : PelKottwitzTripleEntry ℤ ℤ (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) 2 1 :=
    { triple := diagonalSplitTriple
      awayElem := s
      crystElem := s
      centralizerVol := 1
      obstruction := 0 }
  have h1 : pelIsogenyContribution innerConjSymmThreeOrbitalFactor E = 1 := by
    rw [(pelIsogenyContribution_eq_div_prod innerConjSymmThreeOrbitalFactor E).1]
    unfold innerConjSymmThreeOrbitalFactor
    dsimp only [E]
    rw [orbitalIntegral_symmThree_swap, twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
    have hcard :
        (Finset.univ.filter fun y : Equiv.Perm (Fin 3) =>
          y⁻¹ * s * innerConjMonoidHom s y = s).card = 6 := by
      decide
    rw [hcard]
    norm_num
  have h0 :
      pelIsogenyContribution innerConjSymmThreeOrbitalFactor
        { E with crystElem := g⁻¹ * E.crystElem * g } = 0 := by
    rw [(pelIsogenyContribution_eq_div_prod innerConjSymmThreeOrbitalFactor
          { E with crystElem := g⁻¹ * E.crystElem * g }).1]
    unfold innerConjSymmThreeOrbitalFactor
    dsimp only [E]
    rw [twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
    have hcard0 :
        (Finset.univ.filter fun y : Equiv.Perm (Fin 3) =>
          y⁻¹ * (g⁻¹ * s * g) * innerConjMonoidHom s y = s).card = 0 := by
      decide
    rw [hcard0]
    ring
  refine ⟨innerConjSymmThreeOrbitalFactor, E, g, ?_, h1, h0, ?_⟩
  · intro hid
    have hsg : innerConjSymmThreeOrbitalFactor.sigmaAtP g = g :=
      congrArg (fun m : Equiv.Perm (Fin 3) →* _ => m g) hid
    have hne : s⁻¹ * g * s ≠ g := by decide
    exact hne hsg
  · rw [h0, h1]
    exact zero_ne_one

end NumberTheory.KottwitzShinTrace
