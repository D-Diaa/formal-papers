module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.DualDistance
public import PaperLib.InformationTheory.Entropy.PerfectSecrecy
public import PaperLib.InformationTheory.Entropy.QaryEntropy
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Ozarow–Wyner Wiretap Channel II and Wei's Generalized Hamming Weight Equivocation

This module formalizes the Ozarow–Wyner (1984) coset-coding scheme for the noiseless wiretap
channel II over a finite field $F$ and finite coordinate set $\iota$, together with Victor K.
Wei's (1991) exact generalized Hamming weight characterization of worst-case $\mu$-tap
equivocation, Shannon perfect secrecy equivalences, the bridge to uniform subset privacy of linear
hashing, the universal upper bound $\min(k, n - \mu) \log_2 |F|$, and exact optimality of MDS and
Reed–Solomon / Generalized Reed–Solomon dual coset codes.

For a linear coset code $C \le (\iota \to F)$ with Euclidean dual $C^\perp$ of dimension
$k = \dim_F C^\perp = |\iota| - \dim_F C$, a secret $s \in (\iota \to F) \mathbin{/} C$ is encoded
by choosing a uniform codeword $c \in C$ and transmitting $\mathrm{rep}(s) + c$ for any section
$\mathrm{rep}$ of `C.mkQ`. An eavesdropper observing the coordinates in $T \subseteq \iota$ sees
$X_T = \mathrm{tapRestrict}\ T\ X$.

## Main definitions

* `cosetWiretapEnc`, `tapRestrict`, `cosetWiretapTapEnc`: random-coset encoder, coordinate tap
  restriction, and tapped encryption map.
* `wiretapEquivocationNat`, `wiretapEquivocationBits`: exact tap equivocation $H(S \mid X_T)$ in
  nats and base-2 bits under the canonical uniform codeword law.
* `wiretapMinEquivocationBits`: worst-case $\mu$-tap equivocation
  $\Delta(C, \mu) = \min_{|T| = \mu} H_2(S \mid X_T)$ for $\mu \le |\iota|$.
* `maxShortenDim`: maximum dimension of a shortening of a linear code to a subset of given size.

## Main results

* `mkQ_cosetWiretapEnc`, `cipherJointPMF_cosetWiretapTapEnc_eq`: deterministic decoding by the
  legitimate receiver and representative-independence of the joint secret/tap distribution.
* `condEntropyRVReal_cosetWiretap_eq`, `cosetWiretap_equivocation_nat_eq`,
  `cosetWiretap_equivocation_eq`: exact tap equivocation
  $H_2(S \mid X_T) = (\dim_F C^\perp - \dim_F \mathrm{shorten}(C^\perp, T)) \log_2 |F|$.
* `wiretapMinEquivocationBits_eq_sub_maxShortenDim`, `wei_wiretapII_equivocation_hierarchy`,
  `wei_wiretapII_equivocation_eq_zero_iff`: **Wei's Theorem 1 (1991)** relating $\Delta(C, \mu)$ to
  the generalized Hamming weight hierarchy $d_r(C^\perp)$ (splitting cleanly into $r < k$ and
  $r = k$ to avoid the totalized default $d_{k+1}(C^\perp) = 0$).
* `hasPerfectSecrecy_cosetWiretapTapEnc_iff_equivocation_eq`,
  `hasPerfectSecrecy_cosetWiretapTapEnc_iff_shorten_eq_bot`,
  `wiretapMinEquivocationBits_eq_full_iff_forall_hasPerfectSecrecy`,
  `wiretapMinEquivocationBits_eq_full_iff_lt_ghw_one`,
  `wiretapMinEquivocationBits_eq_full_iff_lt_hammingMinDist`,
  `ozarowWyner_perfectSecrecy_iff_lt_ghw_one`, `ozarowWyner_perfectSecrecy_iff`:
  pairwise equivalences characterizing $\mu$-tap perfect secrecy via full equivocation,
  `InformationTheory.HasPerfectSecrecy`, $d_1(C^\perp)$, and dual minimum Hamming distance.
* `ozarowWyner_linearHashSmoothing_bridge`: simultaneous $\mu$-tap perfect secrecy and uniform
  conditional-slice linear hashing when $\mu < d_{\min}(C^\perp)$.
* `ozarowWyner_equivocation_le_min`, `ozarowWyner_minEquivocation_le_min`,
  `ozarowWyner_mds_optimal`, `ozarowWyner_reedSolomon_optimal`, `ozarowWyner_grsNodal_optimal`:
  universal upper bound $\min(k, n - \mu) \log_2 |F|$ and exact attainment by MDS and
  Reed–Solomon / nodal GRS coset codes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Lawrence H. Ozarow and Aaron D. Wyner, *Wire-Tap Channel II*, AT&T Bell Laboratories Technical
  Journal 63 (1984), no. 10, 2135–2157, `doi:10.1002/j.1538-7305.1984.tb00072.x`.
* Victor K. Wei, *Generalized Hamming weights for linear codes*, IEEE Trans. Inform. Theory
  37 (1991), no. 5, 1412–1418, `doi:10.1109/18.133259`.
* W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, `ISBN 978-0-521-78280-7`.

## Tags

wiretap channel II, Ozarow-Wyner, coset coding, equivocation, generalized Hamming weights,
perfect secrecy, MDS codes, Reed-Solomon codes
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory InformationTheory TauCeti

namespace PaperLib.InformationTheory.Cryptography.WiretapII

/-! ### Layer 1: Coset Wiretap Channel II Model and Exact Equivocation -/

section Model

variable {F ι : Type*}

/-- Random-coset Ozarow–Wyner encoder: given a coset code `C : LinearCode F ι` and a choice of
coset representatives `rep : ((ι → F) ⧸ C) → (ι → F)`, encrypts a secret `s : (ι → F) ⧸ C` with
key `c : C` as `rep s + c.1`. -/
def cosetWiretapEnc [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (c : C) (s : (ι → F) ⧸ C) : ι → F :=
  rep s + c.1

/-- Definitional unfolding of `cosetWiretapEnc`. -/
theorem cosetWiretapEnc_def [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (c : C) (s : (ι → F) ⧸ C) :
    cosetWiretapEnc C rep c s = rep s + c.1 := by
  rfl

/-- Coordinate restriction onto a tapped subset `T : Finset ι`. -/
def tapRestrict (T : Finset ι) (x : ι → F) : T → F :=
  fun i ↦ x i.1

/-- Definitional unfolding of `tapRestrict`. -/
theorem tapRestrict_def (T : Finset ι) (x : ι → F) :
    tapRestrict T x = fun i ↦ x i.1 := by
  rfl

/-- Eavesdropper's tapped observation `tapRestrict T (cosetWiretapEnc C rep c s)` of a coset-encoded
codeword on the coordinate subset `T : Finset ι`. -/
def cosetWiretapTapEnc [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (T : Finset ι) (c : C) (s : (ι → F) ⧸ C) : T → F :=
  tapRestrict T (cosetWiretapEnc C rep c s)

/-- Definitional unfolding of `cosetWiretapTapEnc`. -/
theorem cosetWiretapTapEnc_def [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (T : Finset ι) (c : C) (s : (ι → F) ⧸ C) :
    cosetWiretapTapEnc C rep T c s = tapRestrict T (cosetWiretapEnc C rep c s) := by
  rfl

/-- Deterministic noiseless recovery: whenever `rep` is a section of `C.mkQ`, applying `C.mkQ` to
`cosetWiretapEnc C rep c s` recovers the secret `s` for every key `c : C`. -/
theorem mkQ_cosetWiretapEnc [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s)
    (c : C) (s : (ι → F) ⧸ C) :
    C.mkQ (cosetWiretapEnc C rep c s) = s := by
  rw [cosetWiretapEnc_def, map_add, hrep, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero C).mpr c.2, add_zero]

private def cosetSplitEquiv [Ring F] (C : LinearCode F ι)
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s) :
    ((ι → F) ⧸ C) × C ≃ (ι → F) where
  toFun sc := rep sc.1 + sc.2.1
  invFun x :=
    (C.mkQ x, ⟨x - rep (C.mkQ x), by
      rw [← Submodule.Quotient.mk_eq_zero C, ← Submodule.mkQ_apply, map_sub, hrep, sub_self]⟩)
  left_inv sc := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact mkQ_cosetWiretapEnc C rep hrep sc.2 sc.1
    · dsimp only
      rw [show C.mkQ (rep sc.1 + sc.2.1) = sc.1 from mkQ_cosetWiretapEnc C rep hrep sc.2 sc.1,
        add_sub_cancel_left]
  right_inv x := add_sub_cancel (rep (C.mkQ x)) x

private lemma prod_uniformFintype {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).prod (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a ha
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ ha
    exact (e.symm_apply_eq.mpr h).symm

/-- **Representative independence of the coset wiretap law**: for any section `rep` of `C.mkQ`,
the joint secret/tap distribution under independent uniform secret and uniform coset key coincides
with pushing forward the uniform codeword distribution on `ι → F` along
`x ↦ (C.mkQ x, tapRestrict T x)`. -/
theorem cipherJointPMF_cosetWiretapTapEnc_eq [Ring F] [Fintype F] [Fintype ι] [DecidableEq ι]
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s) (T : Finset ι) :
    cipherJointPMF (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
        (cosetWiretapTapEnc C rep T) =
      (PMF.uniformFintype (ι → F)).map (fun x ↦ (C.mkQ x, tapRestrict T x)) := by
  let e := cosetSplitEquiv C rep hrep
  have hcomp :
      (fun x ↦ (C.mkQ x, tapRestrict T x)) ∘ e =
        fun sc ↦ (sc.1, cosetWiretapTapEnc C rep T sc.2 sc.1) := by
    funext ⟨s, c⟩
    exact Prod.ext (mkQ_cosetWiretapEnc C rep hrep c s) rfl
  rw [← map_uniformFintype_equiv e, PMF.map_comp, hcomp, ← prod_uniformFintype, cipherJointPMF_def]

/-- Exact tap equivocation `H(S | X_T)` in nats (natural logarithm) for coset code `C` and tapped
coordinate set `T`, under the canonical uniform codeword law on `ι → F`. -/
def wiretapEquivocationNat [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : MeasurableSpace (ι → F) := ⊤
  let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
  let _ : MeasurableSpace (T → F) := ⊤
  let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
  let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
  condEntropyRVReal C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure

/-- Definitional unfolding of `wiretapEquivocationNat`. -/
theorem wiretapEquivocationNat_def [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationNat C T =
      let _ : DecidableEq ι := Classical.decEq ι
      let _ : MeasurableSpace (ι → F) := ⊤
      let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
      let _ : MeasurableSpace (T → F) := ⊤
      let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
      let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
      condEntropyRVReal C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure := by
  rfl

/-- Exact tap equivocation `H₂(S | X_T)` in bits (base-2 logarithm) for coset code `C` and tapped
coordinate set `T`, under the canonical uniform codeword law on `ι → F`. -/
def wiretapEquivocationBits [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : MeasurableSpace (ι → F) := ⊤
  let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
  let _ : MeasurableSpace (T → F) := ⊤
  let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
  let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
  measureCondEntropyBits C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure

/-- Definitional unfolding of `wiretapEquivocationBits`. -/
theorem wiretapEquivocationBits_def [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationBits C T =
      let _ : DecidableEq ι := Classical.decEq ι
      let _ : MeasurableSpace (ι → F) := ⊤
      let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
      let _ : MeasurableSpace (T → F) := ⊤
      let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
      let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
      measureCondEntropyBits C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure := by
  rfl

/-- Base-2 tap equivocation equals natural-log tap equivocation divided by `Real.log 2`. -/
theorem wiretapEquivocationBits_eq_div_log_two [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationBits C T = wiretapEquivocationNat C T / Real.log 2 := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : MeasurableSpace (ι → F) := ⊤
  let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
  let _ : MeasurableSpace (T → F) := ⊤
  let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
  let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
  rw [wiretapEquivocationBits_def, wiretapEquivocationNat_def]
  exact measureCondEntropyBits_apply C.mkQ (tapRestrict T)
    (PMF.uniformFintype (ι → F)).toMeasure

/-- Worst-case `μ`-tap equivocation `Δ(C, μ) = min_{|T| = μ} H₂(S | X_T)` in bits, guarded by
`hμ : μ ≤ Fintype.card ι` so the `Finset.powersetCard` domain is always nonempty. -/
def wiretapMinEquivocationBits [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (μ : ℕ) (hμ : μ ≤ Fintype.card ι) : ℝ :=
  ((Finset.univ : Finset ι).powersetCard μ).inf'
    (Finset.powersetCard_nonempty.mpr (by simpa using hμ)) (wiretapEquivocationBits C)

/-- Definitional unfolding of `wiretapMinEquivocationBits`. -/
theorem wiretapMinEquivocationBits_def [Field F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (μ : ℕ) (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
      ((Finset.univ : Finset ι).powersetCard μ).inf'
        (Finset.powersetCard_nonempty.mpr (by simpa using hμ)) (wiretapEquivocationBits C) := by
  rfl

end Model

section ExactEquivocation

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

private def tapRestrictLinearMap (T : Finset ι) : (ι → F) →ₗ[F] (T → F) where
  toFun := tapRestrict T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pmf_map_linearMap_uniform_apply {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W]
    (L : V →ₗ[F] W) (y : W) :
    ((PMF.uniformFintype V).map L y).toReal =
      @ite ℝ (y ∈ LinearMap.range L) (Classical.propDecidable _)
        (((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹) 0 := by
  classical
  have hV_card : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := V)
  have hker_card : Fintype.card (LinearMap.ker L) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
    simpa [Nat.card_eq_fintype_card] using
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker L)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hy : y ∈ LinearMap.range L
  · obtain ⟨x₀, hx₀⟩ := hy
    let eFib : {x : V // L x = y} ≃ LinearMap.ker L :=
      { toFun := fun x ↦ ⟨x.1 - x₀, by rw [LinearMap.mem_ker, map_sub, x.2, hx₀, sub_self]⟩
        invFun := fun u ↦ ⟨u.1 + x₀, by rw [map_add, LinearMap.mem_ker.mp u.2, zero_add, hx₀]⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
        right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 x₀) }
    have hfib : (Finset.univ.filter fun x : V ↦ L x = y).card =
        Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
      rw [← Fintype.card_subtype, Fintype.card_congr eFib, hker_card]
    have hsum : (PMF.uniformFintype V).map L y =
        ((Fintype.card F ^ Module.finrank F (LinearMap.ker L) : ℕ) : ℝ≥0∞) *
          ((Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      have hfilt : (∑ x : V, if y = L x then PMF.uniformFintype V x else 0) =
          ∑ _x ∈ Finset.univ.filter (fun x : V ↦ L x = y), ((Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : L x = y
        · rw [ite_eq_left hx.symm, ite_eq_left hx, PMF.uniformFintype_apply]
        · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx]
      rw [hfilt, Finset.sum_const, hfib, nsmul_eq_mul]
    rw [ite_eq_left ⟨x₀, hx₀⟩, hsum, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, hV_card, ← L.finrank_range_add_finrank_ker]
    push_cast
    rw [pow_add, mul_inv, mul_comm ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
  · rw [ite_eq_right hy, PMF.map_apply, tsum_fintype]
    have hzero : (∑ x : V, if y = L x then PMF.uniformFintype V x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      exact ite_eq_right fun h ↦ hy ⟨x, h.symm⟩
    rw [hzero, ENNReal.toReal_zero]

private lemma pmfShannonEntropyReal_map_linearMap_uniform {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W]
    (L : V →ₗ[F] W) :
    pmfShannonEntropyReal ((PMF.uniformFintype V).map L) =
      (Module.finrank F (LinearMap.range L) : ℝ) * Real.log (Fintype.card F) := by
  classical
  set d := Module.finrank F (LinearMap.range L)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqd_ne : q ^ d ≠ 0 := pow_ne_zero d hq_pos.ne'
  have hrng_card : (Finset.univ.filter fun y : W ↦ y ∈ LinearMap.range L).card =
      Fintype.card F ^ d := by
    rw [← Fintype.card_subtype]
    simpa [Nat.card_eq_fintype_card, d] using
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range L)
  rw [pmfShannonEntropyReal_def]
  have hsum : (∑ y : W, Real.negMulLog (((PMF.uniformFintype V).map L y).toReal)) =
      ∑ _y ∈ Finset.univ.filter (fun y : W ↦ y ∈ LinearMap.range L),
        Real.negMulLog ((q ^ d)⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pmf_map_linearMap_uniform_apply L y]
    by_cases hy : y ∈ LinearMap.range L
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy, Real.negMulLog_zero]
  rw [hsum, Finset.sum_const, hrng_card, nsmul_eq_mul, Real.negMulLog_def]
  dsimp only
  rw [Real.log_inv, Real.log_pow]
  push_cast [q]
  field_simp

private lemma shannonEntropyRVReal_linearMap_uniform {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [AddCommGroup W] [Module F W] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (L : V →ₗ[F] W) :
    shannonEntropyRVReal L (PMF.uniformFintype V).toMeasure =
      (Module.finrank F (LinearMap.range L) : ℝ) * Real.log (Fintype.card F) := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map L _ Measurable.of_discrete,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_linearMap_uniform]

omit [Fintype F] [Fintype ι] in
private lemma finrank_range_tapRestrictLinearMap (T : Finset ι) :
    Module.finrank F (LinearMap.range (tapRestrictLinearMap (F := F) T)) = T.card := by
  classical
  have htop : LinearMap.range (tapRestrictLinearMap (F := F) T) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨fun i ↦ if hi : i ∈ T then y ⟨i, hi⟩ else 0, ?_⟩
    ext ⟨i, hi⟩
    change tapRestrict T (fun i ↦ if hi : i ∈ T then y ⟨i, hi⟩ else 0) ⟨i, hi⟩ = y ⟨i, hi⟩
    rw [tapRestrict_def]
    exact dite_eq_left hi
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

omit [Fintype F] in
private lemma finrank_range_mkQ_prod_tapRestrict (C : LinearCode F ι) (T : Finset ι) :
    Module.finrank F (LinearMap.range (C.mkQ.prod (tapRestrictLinearMap (F := F) T))) =
      T.card +
        (Module.finrank F C.euclideanDual -
          Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι))) := by
  classical
  let Φ : (ι → F) →ₗ[F] ((ι → F) ⧸ C) × (T → F) :=
    C.mkQ.prod (tapRestrictLinearMap (F := F) T)
  have hker_eq : LinearMap.ker Φ =
      (C : Submodule F (ι → F)) ⊓
        Submodule.pi ((T : Set ι)ᶜ)ᶜ fun _ ↦ (⊥ : Submodule F F) := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have h1 : C.mkQ x = 0 := congrArg Prod.fst hx
      have h2 : tapRestrict T x = 0 := congrArg Prod.snd hx
      refine ⟨(Submodule.Quotient.mk_eq_zero C).mp h1, Submodule.mem_pi.mpr fun i hi ↦ ?_⟩
      rw [compl_compl, Finset.mem_coe] at hi
      rw [Submodule.mem_bot]
      have h2i := congrFun h2 ⟨i, hi⟩
      rwa [tapRestrict_def] at h2i
    · rintro ⟨hxC, hxpi⟩
      rw [LinearMap.mem_ker]
      refine Prod.ext ((Submodule.Quotient.mk_eq_zero C).mpr hxC) ?_
      ext ⟨i, hi⟩
      change tapRestrict T x ⟨i, hi⟩ = 0
      rw [tapRestrict_def]
      exact (Submodule.mem_bot F).mp
        (Submodule.mem_pi.mp hxpi i (by rwa [compl_compl, Finset.mem_coe]))
  have hker_dim : Module.finrank F (LinearMap.ker Φ) =
      Module.finrank F (TauCeti.shorten C (T : Set ι)ᶜ) := by
    rw [TauCeti.finrank_shorten_eq, hker_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrn
  dsimp only [Φ] at hrn
  have hps := TauCeti.finrank_puncture_add_finrank_shorten_compl C (T : Set ι)
  have hdual_T := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C (T : Set ι))
  rw [TauCeti.euclideanDual_puncture (T : Set ι) C, ← Nat.card_eq_fintype_card] at hdual_T
  have hcardT : Nat.card (T : Set ι) = T.card := by simp
  rw [hcardT] at hdual_T
  have hdual_C := Submodule.finrank_add_finrank_euclideanDual C
  have hle_short := TauCeti.finrank_shorten_le C.euclideanDual (T : Set ι)
  omega

/-- **Exact tap equivocation in nats (arbitrary discrete measurable spaces)**: for every linear
code `C : LinearCode F ι` and tapped coordinate subset `T : Finset ι`,
`H(S | X_T) = (dim C⊥ - dim shorten(C⊥, T)) * log |F|`. -/
theorem condEntropyRVReal_cosetWiretap_eq [DecidableEq ι] (C : LinearCode F ι) (T : Finset ι)
    [MeasurableSpace (ι → F)] [DiscreteMeasurableSpace (ι → F)]
    [Fintype ((ι → F) ⧸ C)]
    [MeasurableSpace ((ι → F) ⧸ C)] [MeasurableSingletonClass ((ι → F) ⧸ C)]
    [MeasurableSpace (T → F)] [MeasurableSingletonClass (T → F)] :
    condEntropyRVReal C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure =
      ((Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) : ℕ) : ℝ) *
        Real.log (Fintype.card F) := by
  let P : Measure (ι → F) := (PMF.uniformFintype (ι → F)).toMeasure
  have hchain := shannonEntropyRVReal_prod_eq_right (P := P)
    (U := C.mkQ) (V := tapRestrict T)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hjoint : shannonEntropyRVReal (fun x ↦ (C.mkQ x, tapRestrict T x)) P =
      (Module.finrank F (LinearMap.range (C.mkQ.prod (tapRestrictLinearMap (F := F) T))) : ℝ) *
        Real.log (Fintype.card F) :=
    shannonEntropyRVReal_linearMap_uniform (C.mkQ.prod (tapRestrictLinearMap (F := F) T))
  have htap : shannonEntropyRVReal (tapRestrict T) P =
      (T.card : ℝ) * Real.log (Fintype.card F) := by
    rw [← finrank_range_tapRestrictLinearMap (F := F) T]
    exact shannonEntropyRVReal_linearMap_uniform (tapRestrictLinearMap (F := F) T)
  have hdim : (Module.finrank F
      (LinearMap.range (C.mkQ.prod (tapRestrictLinearMap (F := F) T))) : ℝ) =
      (T.card : ℝ) + ((Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) : ℕ) : ℝ) := by
    exact_mod_cast finrank_range_mkQ_prod_tapRestrict C T
  rw [hjoint, htap, hdim] at hchain
  linarith

/-- **Exact tap equivocation in nats**: for every `C : LinearCode F ι` and `T : Finset ι`,
`wiretapEquivocationNat C T = (dim C⊥ - dim shorten(C⊥, T)) * log |F|`. -/
theorem cosetWiretap_equivocation_nat_eq (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationNat C T =
      ((Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) : ℕ) : ℝ) *
        Real.log (Fintype.card F) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : MeasurableSpace (ι → F) := ⊤
  let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
  let _ : MeasurableSpace (T → F) := ⊤
  let _ : Finite ((ι → F) ⧸ C) := Finite.of_surjective C.mkQ (Submodule.mkQ_surjective C)
  let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
  rw [wiretapEquivocationNat_def]
  exact condEntropyRVReal_cosetWiretap_eq C T

/-- `wiretapEquivocationNat C T` agrees with `condEntropyRVReal C.mkQ (tapRestrict T)` for any
discrete measurable space and `Fintype` instances. -/
theorem wiretapEquivocationNat_eq_condEntropyRVReal [DecidableEq ι]
    (C : LinearCode F ι) (T : Finset ι)
    [MeasurableSpace (ι → F)] [DiscreteMeasurableSpace (ι → F)]
    [Fintype ((ι → F) ⧸ C)]
    [MeasurableSpace ((ι → F) ⧸ C)] [MeasurableSingletonClass ((ι → F) ⧸ C)]
    [MeasurableSpace (T → F)] [MeasurableSingletonClass (T → F)] :
    wiretapEquivocationNat C T =
      condEntropyRVReal C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure := by
  rw [cosetWiretap_equivocation_nat_eq, condEntropyRVReal_cosetWiretap_eq]

/-- `wiretapEquivocationBits C T` agrees with `measureCondEntropyBits C.mkQ (tapRestrict T)` for
any discrete measurable space and `Fintype` instances. -/
theorem wiretapEquivocationBits_eq_measureCondEntropyBits [DecidableEq ι]
    (C : LinearCode F ι) (T : Finset ι)
    [MeasurableSpace (ι → F)] [DiscreteMeasurableSpace (ι → F)]
    [Fintype ((ι → F) ⧸ C)]
    [MeasurableSpace ((ι → F) ⧸ C)] [MeasurableSingletonClass ((ι → F) ⧸ C)]
    [MeasurableSpace (T → F)] [MeasurableSingletonClass (T → F)] :
    wiretapEquivocationBits C T =
      measureCondEntropyBits C.mkQ (tapRestrict T) (PMF.uniformFintype (ι → F)).toMeasure := by
  rw [wiretapEquivocationBits_eq_div_log_two, measureCondEntropyBits_apply,
    wiretapEquivocationNat_eq_condEntropyRVReal]

/-- **Exact tap equivocation in bits (Ozarow–Wyner '84 / Wei '91)**: for every linear code
`C : LinearCode F ι` and every tapped coordinate subset `T : Finset ι`,
`wiretapEquivocationBits C T = (dim C⊥ - dim shorten(C⊥, T)) * log₂ |F|`. -/
theorem cosetWiretap_equivocation_eq (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationBits C T =
      ((Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
  rw [wiretapEquivocationBits_eq_div_log_two, cosetWiretap_equivocation_nat_eq,
    mul_div_assoc, Real.logb]

end ExactEquivocation

/-! ### Layer 2: Wei '91 Theorem 1 (GHW Equivocation Hierarchy) -/

section WeiHierarchy

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Maximum dimension of a shortening `TauCeti.shorten D T` over all `μ`-element coordinate subsets
`T : Finset ι` (returning the `Finset.sup` default `0` when `μ > Fintype.card ι`). -/
def maxShortenDim (D : LinearCode F ι) (μ : ℕ) : ℕ :=
  ((Finset.univ : Finset ι).powersetCard μ).sup
    fun T : Finset ι ↦ Module.finrank F (TauCeti.shorten D (T : Set ι))

/-- Definitional unfolding of `maxShortenDim`. -/
theorem maxShortenDim_def (D : LinearCode F ι) (μ : ℕ) :
    maxShortenDim D μ =
      ((Finset.univ : Finset ι).powersetCard μ).sup
        fun T : Finset ι ↦ Module.finrank F (TauCeti.shorten D (T : Set ι)) := by
  rfl

private lemma le_maxShortenDim_iff (D : LinearCode F ι) {r μ : ℕ}
    (hμ : μ ≤ Fintype.card ι) :
    r ≤ maxShortenDim D μ ↔
      ∃ S : Set ι, S.ncard = μ ∧ r ≤ Module.finrank F (TauCeti.shorten D S) := by
  classical
  have hne : ((Finset.univ : Finset ι).powersetCard μ).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hμ)
  obtain ⟨T₀, hT₀, hsup⟩ :=
    Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard μ) hne
      (fun T : Finset ι ↦ Module.finrank F (TauCeti.shorten D (T : Set ι)))
  constructor
  · intro hr
    rw [maxShortenDim_def, hsup] at hr
    exact ⟨(T₀ : Set ι), by simpa using (Finset.mem_powersetCard.mp hT₀).2, hr⟩
  · rintro ⟨S, hScard, hrS⟩
    let T : Finset ι := S.toFinset
    have hTmem : T ∈ (Finset.univ : Finset ι).powersetCard μ := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ T, ?_⟩
      rwa [← Set.ncard_eq_toFinset_card' S]
    have hTS : (T : Set ι) = S := Set.coe_toFinset S
    rw [maxShortenDim_def]
    refine hrS.trans ?_
    rw [← hTS]
    exact Finset.le_sup
      (f := fun U : Finset ι ↦ Module.finrank F (TauCeti.shorten D (U : Set ι))) hTmem

private lemma generalizedHammingWeight_le_iff_le_maxShortenDim (D : LinearCode F ι)
    {r μ : ℕ} (hr : r ≤ Module.finrank F D) (hμ : μ ≤ Fintype.card ι) :
    TauCeti.generalizedHammingWeight D r ≤ μ ↔ r ≤ maxShortenDim D μ :=
  (TauCeti.generalizedHammingWeight_le_iff_exists_shorten hr hμ).trans
    (le_maxShortenDim_iff D hμ).symm

/-- `maxShortenDim D μ` never exceeds `Module.finrank F D` for `μ ≤ Fintype.card ι`. -/
theorem maxShortenDim_le_finrank (D : LinearCode F ι) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    maxShortenDim D μ ≤ Module.finrank F D := by
  rcases (le_maxShortenDim_iff D hμ).mp le_rfl with ⟨S, _, hle⟩
  exact hle.trans (TauCeti.finrank_shorten_le D S)

private lemma logb_two_card_pos [Fintype F] : 0 < Real.logb 2 (Fintype.card F) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (Fintype.one_lt_card (α := F)))

/-- Worst-case `μ`-tap equivocation in terms of the maximum shortening dimension of
`C.euclideanDual` over `μ`-element coordinate subsets. -/
theorem wiretapMinEquivocationBits_eq_sub_maxShortenDim [Fintype F]
    (C : LinearCode F ι) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
      ((Module.finrank F C.euclideanDual - maxShortenDim C.euclideanDual μ : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card F) := (logb_two_card_pos (F := F)).le
  have hne : ((Finset.univ : Finset ι).powersetCard μ).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hμ)
  apply le_antisymm
  · obtain ⟨T₀, hT₀, hsup⟩ :=
      Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard μ) hne
        (fun T : Finset ι ↦ Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)))
    calc
      wiretapMinEquivocationBits C μ hμ ≤ wiretapEquivocationBits C T₀ :=
        Finset.inf'_le (wiretapEquivocationBits C) hT₀
      _ = ((Module.finrank F C.euclideanDual - maxShortenDim C.euclideanDual μ : ℕ) : ℝ) *
            Real.logb 2 (Fintype.card F) := by
        rw [cosetWiretap_equivocation_eq, maxShortenDim_def, hsup]
  · rw [wiretapMinEquivocationBits_def]
    refine Finset.le_inf' hne _ fun T hT ↦ ?_
    rw [cosetWiretap_equivocation_eq]
    have hle : Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) ≤
        maxShortenDim C.euclideanDual μ :=
      Finset.le_sup
        (f := fun U : Finset ι ↦
          Module.finrank F (TauCeti.shorten C.euclideanDual (U : Set ι))) hT
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    exact_mod_cast Nat.sub_le_sub_left hle (Module.finrank F C.euclideanDual)

/-- **Wei's Theorem 1 (1991) — GHW Equivocation Hierarchy (`r < k`)**: for any linear code
`C : LinearCode F ι` with dual dimension `k := Module.finrank F C.euclideanDual`, any
`μ ≤ Fintype.card ι`, and any `r < k` (keeping `d_{r+1}(C⊥)` strictly inside the non-totalized
range), the worst-case `μ`-tap equivocation equals `(k - r) * log₂ |F|` if and only if
`d_r(C⊥) ≤ μ < d_{r+1}(C⊥)`. -/
theorem wei_wiretapII_equivocation_hierarchy [Fintype F]
    (C : LinearCode F ι) {μ r : ℕ} (hμ : μ ≤ Fintype.card ι)
    (hr : r < Module.finrank F C.euclideanDual) :
    wiretapMinEquivocationBits C μ hμ =
        ((Module.finrank F C.euclideanDual - r : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) ↔
      TauCeti.generalizedHammingWeight C.euclideanDual r ≤ μ ∧
        μ < TauCeti.generalizedHammingWeight C.euclideanDual (r + 1) := by
  have hlog_ne : Real.logb 2 (Fintype.card F) ≠ 0 := (logb_two_card_pos (F := F)).ne'
  have hm_le : maxShortenDim C.euclideanDual μ ≤ Module.finrank F C.euclideanDual :=
    maxShortenDim_le_finrank C.euclideanDual hμ
  rw [wiretapMinEquivocationBits_eq_sub_maxShortenDim C hμ, mul_left_inj' hlog_ne, Nat.cast_inj]
  have hsub_iff :
      Module.finrank F C.euclideanDual - maxShortenDim C.euclideanDual μ =
        Module.finrank F C.euclideanDual - r ↔
      r ≤ maxShortenDim C.euclideanDual μ ∧ ¬ r + 1 ≤ maxShortenDim C.euclideanDual μ := by
    omega
  rw [hsub_iff,
    ← generalizedHammingWeight_le_iff_le_maxShortenDim C.euclideanDual hr.le hμ,
    ← generalizedHammingWeight_le_iff_le_maxShortenDim C.euclideanDual hr hμ,
    not_le]

/-- **Wei's Theorem 1 (1991) — Top Boundary (`r = k`)**: for any linear code `C : LinearCode F ι`
and `μ ≤ Fintype.card ι`, the worst-case `μ`-tap equivocation vanishes if and only if
`d_k(C⊥) ≤ μ`, where `k = Module.finrank F C.euclideanDual`. -/
theorem wei_wiretapII_equivocation_eq_zero_iff [Fintype F]
    (C : LinearCode F ι) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ = 0 ↔
      TauCeti.generalizedHammingWeight C.euclideanDual (Module.finrank F C.euclideanDual) ≤ μ := by
  have hlog_ne : Real.logb 2 (Fintype.card F) ≠ 0 := (logb_two_card_pos (F := F)).ne'
  rw [wiretapMinEquivocationBits_eq_sub_maxShortenDim C hμ, mul_eq_zero,
    or_iff_left hlog_ne, Nat.cast_eq_zero, Nat.sub_eq_zero_iff_le,
    ← generalizedHammingWeight_le_iff_le_maxShortenDim C.euclideanDual le_rfl hμ]

end WeiHierarchy

/-! ### Layer 3: Ozarow–Wyner Perfect Secrecy and LinearHashSmoothing Bridge -/

section PerfectSecrecyBridge

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

omit [Fintype F] in
private lemma finrank_quotient_eq_finrank_euclideanDual (C : LinearCode F ι) :
    Module.finrank F ((ι → F) ⧸ C) = Module.finrank F C.euclideanDual := by
  have hq := Submodule.finrank_quotient_add_finrank C
  have hd := Submodule.finrank_add_finrank_euclideanDual C
  rw [Module.finrank_fintype_fun_eq_card] at hq
  omega

/-- Single-tap Shannon perfect secrecy equivalence: for any section `rep` of `C.mkQ` and any tapped
coordinate set `T`, `cosetWiretapTapEnc C rep T` achieves `HasPerfectSecrecy` under uniform secret
and uniform key if and only if `wiretapEquivocationBits C T = dim C⊥ * log₂ |F|`. -/
theorem hasPerfectSecrecy_cosetWiretapTapEnc_iff_equivocation_eq
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s) (T : Finset ι) :
    HasPerfectSecrecy (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
        (cosetWiretapTapEnc C rep T) ↔
      wiretapEquivocationBits C T =
        (Module.finrank F C.euclideanDual : ℝ) * Real.logb 2 (Fintype.card F) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : MeasurableSpace (ι → F) := ⊤
  let _ : MeasurableSpace ((ι → F) ⧸ C) := ⊤
  let _ : MeasurableSpace (T → F) := ⊤
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hasPerfectSecrecy_iff_condEntropyReal_eq,
    cipherJointPMF_cosetWiretapTapEnc_eq C rep hrep T,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete, ← condEntropyRVReal_def,
    ← wiretapEquivocationNat_eq_condEntropyRVReal]
  have hprior : pmfShannonEntropyReal (PMF.uniformFintype ((ι → F) ⧸ C)) =
      (Module.finrank F C.euclideanDual : ℝ) * Real.log (Fintype.card F) := by
    rw [(pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ((ι → F) ⧸ C))).mpr rfl]
    have hcard : Fintype.card ((ι → F) ⧸ C) =
        Fintype.card F ^ Module.finrank F C.euclideanDual := by
      rw [← finrank_quotient_eq_finrank_euclideanDual C]
      simpa [Nat.card_eq_fintype_card] using
        Module.natCard_eq_pow_finrank (K := F) (V := (ι → F) ⧸ C)
    rw [hcard, Nat.cast_pow, Real.log_pow]
  rw [hprior, wiretapEquivocationBits_eq_div_log_two, Real.logb, ← mul_div_assoc]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (div_left_inj₀ hlog2_ne).mp h⟩

omit [Fintype F] in
/-- Single-tap shortening characterization of perfect secrecy: `cosetWiretapTapEnc C rep T` has
perfect secrecy if and only if `TauCeti.shorten C.euclideanDual (T : Set ι) = ⊥`. -/
theorem hasPerfectSecrecy_cosetWiretapTapEnc_iff_shorten_eq_bot [Finite F]
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s) (T : Finset ι) :
    HasPerfectSecrecy (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
        (cosetWiretapTapEnc C rep T) ↔
      TauCeti.shorten C.euclideanDual (T : Set ι) = ⊥ := by
  let _ : Fintype F := Fintype.ofFinite F
  have hlog_ne : Real.logb 2 (Fintype.card F) ≠ 0 := (logb_two_card_pos (F := F)).ne'
  have hle := TauCeti.finrank_shorten_le C.euclideanDual (T : Set ι)
  rw [hasPerfectSecrecy_cosetWiretapTapEnc_iff_equivocation_eq C rep hrep T,
    cosetWiretap_equivocation_eq, mul_left_inj' hlog_ne, Nat.cast_inj,
    show Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) =
        Module.finrank F C.euclideanDual ↔
      Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) = 0 by omega,
    Submodule.finrank_eq_zero]

/-- Worst-case `μ`-tap equivocation equals the full secret entropy `dim C⊥ * log₂ |F|` if and only
if `cosetWiretapTapEnc C rep T` achieves Shannon perfect secrecy for every `μ`-element tap set `T`.
-/
theorem wiretapMinEquivocationBits_eq_full_iff_forall_hasPerfectSecrecy
    (C : LinearCode F ι) [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s)
    {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
        (Module.finrank F C.euclideanDual : ℝ) * Real.logb 2 (Fintype.card F) ↔
      ∀ T : Finset ι, T.card = μ →
        HasPerfectSecrecy (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
          (cosetWiretapTapEnc C rep T) := by
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card F) := (logb_two_card_pos (F := F)).le
  have hne : ((Finset.univ : Finset ι).powersetCard μ).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hμ)
  have hupper : ∀ T : Finset ι,
      wiretapEquivocationBits C T ≤
        (Module.finrank F C.euclideanDual : ℝ) * Real.logb 2 (Fintype.card F) := fun T ↦ by
    rw [cosetWiretap_equivocation_eq]
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    exact_mod_cast Nat.sub_le _ _
  constructor
  · intro hfull T hT
    rw [hasPerfectSecrecy_cosetWiretapTapEnc_iff_equivocation_eq C rep hrep T]
    refine le_antisymm (hupper T) ?_
    rw [← hfull]
    exact Finset.inf'_le (wiretapEquivocationBits C)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)
  · intro hsec
    obtain ⟨T₀, hT₀⟩ := hne
    refine le_antisymm ((Finset.inf'_le (wiretapEquivocationBits C) hT₀).trans (hupper T₀)) ?_
    rw [wiretapMinEquivocationBits_def]
    refine Finset.le_inf' ⟨T₀, hT₀⟩ _ fun T hT ↦ ?_
    have hTcard : T.card = μ := (Finset.mem_powersetCard.mp hT).2
    exact ((hasPerfectSecrecy_cosetWiretapTapEnc_iff_equivocation_eq C rep hrep T).mp
      (hsec T hTcard)).ge

/-- For a nonzero dual code `C.euclideanDual ≠ ⊥`, full `μ`-tap equivocation holds if and only if
`μ < d₁(C⊥)`. -/
theorem wiretapMinEquivocationBits_eq_full_iff_lt_ghw_one
    (C : LinearCode F ι) (hC : C.euclideanDual ≠ ⊥) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
        (Module.finrank F C.euclideanDual : ℝ) * Real.logb 2 (Fintype.card F) ↔
      μ < TauCeti.generalizedHammingWeight C.euclideanDual 1 := by
  have _ : Nontrivial C.euclideanDual := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 0 < Module.finrank F C.euclideanDual := Module.finrank_pos
  simpa only [Nat.sub_zero, TauCeti.generalizedHammingWeight_zero, Nat.zero_le, true_and,
    zero_add] using wei_wiretapII_equivocation_hierarchy C hμ hk_pos

/-- For a nonzero dual code `C.euclideanDual ≠ ⊥`, full `μ`-tap equivocation holds if and only if
`μ` is strictly below the dual minimum Hamming distance. -/
theorem wiretapMinEquivocationBits_eq_full_iff_lt_hammingMinDist [DecidableEq F]
    (C : LinearCode F ι) (hC : C.euclideanDual ≠ ⊥) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
        (Module.finrank F C.euclideanDual : ℝ) * Real.logb 2 (Fintype.card F) ↔
      μ < (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  rw [wiretapMinEquivocationBits_eq_full_iff_lt_ghw_one C hC hμ,
    TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hC]

omit [Fintype F] in
/-- For a nonzero dual code `C.euclideanDual ≠ ⊥`, `μ`-tap Shannon perfect secrecy holds if and
only if `μ < d₁(C⊥)`. -/
theorem ozarowWyner_perfectSecrecy_iff_lt_ghw_one [Finite F]
    (C : LinearCode F ι) (hC : C.euclideanDual ≠ ⊥)
    [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s)
    {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    (∀ T : Finset ι, T.card = μ →
        HasPerfectSecrecy (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
          (cosetWiretapTapEnc C rep T)) ↔
      μ < TauCeti.generalizedHammingWeight C.euclideanDual 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (wiretapMinEquivocationBits_eq_full_iff_forall_hasPerfectSecrecy C rep hrep hμ).symm.trans
    (wiretapMinEquivocationBits_eq_full_iff_lt_ghw_one C hC hμ)

omit [Fintype F] in
/-- **Ozarow–Wyner Perfect Secrecy Characterization**: for any linear code `C : LinearCode F ι`
with `C.euclideanDual ≠ ⊥`, any `μ ≤ Fintype.card ι`, and any section `rep` of `C.mkQ`, the coset
scheme achieves Shannon perfect secrecy against every `μ`-element tap set `T` if and only if
`μ < (C.euclideanDual : Set (ι → F)).hammingMinDist`. -/
theorem ozarowWyner_perfectSecrecy_iff [Finite F] [DecidableEq F]
    (C : LinearCode F ι) (hC : C.euclideanDual ≠ ⊥)
    [Fintype ((ι → F) ⧸ C)] [Fintype C]
    (rep : ((ι → F) ⧸ C) → (ι → F)) (hrep : ∀ s, C.mkQ (rep s) = s)
    {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    (∀ T : Finset ι, T.card = μ →
        HasPerfectSecrecy (PMF.uniformFintype ((ι → F) ⧸ C)) (PMF.uniformFintype C)
          (cosetWiretapTapEnc C rep T)) ↔
      μ < (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  rw [ozarowWyner_perfectSecrecy_iff_lt_ghw_one C hC rep hrep hμ,
    TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hC]

/-- **Bridge between Ozarow–Wyner perfect secrecy and linear-hash smoothing**: for any generator
matrix `G : Matrix (Fin m) (Fin n) F` with `C := G.generatedBy`, `C.euclideanDual ≠ ⊥`, and
`μ < d_min(C⊥)`, every tap subset `T : Finset (Fin n)` of size `T.card ≤ μ` simultaneously yields
Shannon perfect secrecy of `cosetWiretapTapEnc C rep T` and exact uniform smoothing
`linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) T z hz) G = uniformFintype`. -/
theorem ozarowWyner_linearHashSmoothing_bridge [DecidableEq F] {m n μ : ℕ}
    (G : Matrix (Fin m) (Fin n) F)
    (hC : G.generatedBy.euclideanDual ≠ ⊥)
    (hμ : μ < (G.generatedBy.euclideanDual : Set (Fin n → F)).hammingMinDist)
    [Fintype ((Fin n → F) ⧸ G.generatedBy)] [Fintype G.generatedBy]
    (rep : ((Fin n → F) ⧸ G.generatedBy) → (Fin n → F))
    (hrep : ∀ s, G.generatedBy.mkQ (rep s) = s)
    (T : Finset (Fin n)) (hT : T.card ≤ μ) :
    HasPerfectSecrecy (PMF.uniformFintype ((Fin n → F) ⧸ G.generatedBy))
        (PMF.uniformFintype G.generatedBy) (cosetWiretapTapEnc G.generatedBy rep T) ∧
      ∀ (z : T → F) (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) T).support),
        linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) T z hz) G =
          PMF.uniformFintype (Fin n → F) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hT_le : T.card ≤ Fintype.card (Fin n) := by simpa using T.card_le_univ
    exact (ozarowWyner_perfectSecrecy_iff G.generatedBy hC rep hrep hT_le).mpr
      (hT.trans_lt hμ) T rfl
  · refine linearHashPMF_condSlicePMF_uniform_eq_uniform_of_dual G (fun x hx hx0 ↦ ?_) T hT z hz
    exact hμ.trans_le (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx hx0)

end PerfectSecrecyBridge

/-! ### Layer 4: Universal Upper Bound and MDS / Reed–Solomon Exact Optimality -/

section Optimality

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- **Universal tap-equivocation upper bound**: for every linear code `C : LinearCode F ι` and
every tapped coordinate subset `T : Finset ι`,
`H₂(S | X_T) ≤ min(dim C⊥, |ι| - |T|) * log₂ |F|`. -/
theorem ozarowWyner_equivocation_le_min (C : LinearCode F ι) (T : Finset ι) :
    wiretapEquivocationBits C T ≤
      (min (Module.finrank F C.euclideanDual) (Fintype.card ι - T.card) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
  classical
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card F) := (logb_two_card_pos (F := F)).le
  have hps := TauCeti.finrank_shorten_add_finrank_puncture_compl C.euclideanDual (T : Set ι)
  have hcard_compl : Fintype.card ((T : Set ι)ᶜ : Set ι) = Fintype.card ι - T.card := by
    rw [← Nat.card_eq_fintype_card, ← Finset.coe_compl, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Finset.card_compl]
  have hpunc_le : Module.finrank F (TauCeti.puncture C.euclideanDual (T : Set ι)ᶜ) ≤
      Fintype.card ι - T.card := by
    have hsub := Submodule.finrank_le (TauCeti.puncture C.euclideanDual (T : Set ι)ᶜ)
    rwa [Module.finrank_fintype_fun_eq_card, hcard_compl] at hsub
  have hsub_le :
      Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) ≤
      Fintype.card ι - T.card := by
    have heq : Module.finrank F C.euclideanDual -
        Module.finrank F (TauCeti.shorten C.euclideanDual (T : Set ι)) =
        Module.finrank F (TauCeti.puncture C.euclideanDual (T : Set ι)ᶜ) :=
      Nat.sub_eq_of_eq_add' hps.symm
    exact heq ▸ hpunc_le
  rw [cosetWiretap_equivocation_eq]
  refine mul_le_mul_of_nonneg_right ?_ hlog_nn
  rw [← Nat.cast_sub (Finset.card_le_univ T), ← Nat.cast_min]
  exact_mod_cast le_min (Nat.sub_le _ _) hsub_le

/-- **Universal worst-case `μ`-tap equivocation upper bound**: for every linear code
`C : LinearCode F ι` and `μ ≤ Fintype.card ι`,
`Δ(C, μ) ≤ min(dim C⊥, |ι| - μ) * log₂ |F|`. -/
theorem ozarowWyner_minEquivocation_le_min (C : LinearCode F ι)
    {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ ≤
      (min (Module.finrank F C.euclideanDual) (Fintype.card ι - μ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
  obtain ⟨T, hT⟩ := Finset.powersetCard_nonempty.mpr (by simpa using hμ :
    μ ≤ (Finset.univ : Finset ι).card)
  have hTcard : T.card = μ := (Finset.mem_powersetCard.mp hT).2
  exact (Finset.inf'_le (wiretapEquivocationBits C) hT).trans
    (hTcard ▸ ozarowWyner_equivocation_le_min C T)

/-- **Exact MDS optimality (Ozarow–Wyner '84 / Wei '91)**: if `C.euclideanDual` is MDS, then `C`
attains the universal upper bound `min(dim C⊥, |ι| - μ) * log₂ |F|` for every
`μ ≤ Fintype.card ι`. -/
theorem ozarowWyner_mds_optimal [DecidableEq F] (C : LinearCode F ι)
    (hMDS : TauCeti.IsMDS C.euclideanDual) {μ : ℕ} (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits C μ hμ =
      (min (Module.finrank F C.euclideanDual) (Fintype.card ι - μ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
  set n := Fintype.card ι
  set k := Module.finrank F C.euclideanDual
  have hCne : C.euclideanDual ≠ ⊥ := ((TauCeti.isMDS_def C.euclideanDual).mp hMDS).1
  have _ : Nontrivial C.euclideanDual := Submodule.nontrivial_iff_ne_bot.mpr hCne
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hk_le : k ≤ n := by
    simpa [k, n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C.euclideanDual
  rw [← Nat.cast_sub hμ, ← Nat.cast_min]
  by_cases h1 : μ ≤ n - k
  · have hmin : min k (n - μ) = k := min_eq_left (by omega)
    rw [hmin]
    have hd1 := TauCeti.generalizedHammingWeight_eq_of_isMDS hMDS le_rfl hk_pos
    exact (wiretapMinEquivocationBits_eq_full_iff_lt_ghw_one C hCne hμ).mpr (by omega)
  · by_cases h2 : μ < n
    · set r := μ - (n - k)
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k := by omega
      have hmin : min k (n - μ) = k - r := by omega
      rw [hmin]
      have hdr := TauCeti.generalizedHammingWeight_eq_of_isMDS hMDS hr1 hrk.le
      have hdr1 := TauCeti.generalizedHammingWeight_eq_of_isMDS hMDS
        (r := r + 1) (by omega) (by omega)
      refine (wei_wiretapII_equivocation_hierarchy C hμ hrk).mpr ?_
      rw [hdr, hdr1]
      exact ⟨by omega, by omega⟩
    · have hμn : μ = n := by omega
      have hmin : min k (n - μ) = 0 := by omega
      rw [hmin, Nat.cast_zero, zero_mul]
      have hdk := TauCeti.generalizedHammingWeight_eq_of_isMDS hMDS
        (r := Module.finrank F C.euclideanDual) hk_pos le_rfl
      refine (wei_wiretapII_equivocation_eq_zero_iff C hμ).mpr ?_
      rw [hdk]
      omega

/-- **Reed–Solomon dual wiretap II optimality**: for any injective evaluation map `α : ι → F` and
`1 ≤ k ≤ Fintype.card ι`, the dual Reed–Solomon coset code
`C := (TauCeti.reedSolomonCode α k).euclideanDual` achieves exact optimal equivocation
`min(k, |ι| - μ) * log₂ |F|` for every `μ ≤ Fintype.card ι`. -/
theorem ozarowWyner_reedSolomon_optimal
    {α : ι → F} (hα : Function.Injective α) {k μ : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits (TauCeti.reedSolomonCode α k).euclideanDual μ hμ =
      (min k (Fintype.card ι - μ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  classical
  have hMDS : TauCeti.IsMDS (TauCeti.reedSolomonCode α k).euclideanDual.euclideanDual := by
    rw [Submodule.euclideanDual_euclideanDual]
    exact TauCeti.isMDS_reedSolomonCode hα hk1 hk
  have hdim : Module.finrank F (TauCeti.reedSolomonCode α k).euclideanDual.euclideanDual = k := by
    rw [Submodule.euclideanDual_euclideanDual]
    exact TauCeti.finrank_reedSolomonCode hα hk
  simpa only [hdim] using
    ozarowWyner_mds_optimal (TauCeti.reedSolomonCode α k).euclideanDual hMDS hμ

/-- Explicit Generalized Reed–Solomon form of `ozarowWyner_reedSolomon_optimal` using the nodal
weight dual identification `(reedSolomonCode α k)⊥ = grsCode α (grsNodalUnit hα) (n - k)`. -/
theorem ozarowWyner_grsNodal_optimal
    {α : ι → F} (hα : Function.Injective α) {k μ : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hμ : μ ≤ Fintype.card ι) :
    wiretapMinEquivocationBits
        (TauCeti.grsCode α (TauCeti.grsNodalUnit hα) (Fintype.card ι - k)) μ hμ =
      (min k (Fintype.card ι - μ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  rw [← TauCeti.euclideanDual_reedSolomonCode hα hk]
  exact ozarowWyner_reedSolomon_optimal hα hk1 hk hμ

end Optimality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete MDS Reed–Solomon witness over `F = ZMod 5`, `ι = Fin 4`, `α i = (i.val : ZMod 5)`,
`k = 2`: `Δ(C, 2) = 2 * log₂ 5`, `Δ(C, 3) = log₂ 5`, and `Δ(C, 4) = 0`. -/
example :
    let α : Fin 4 → ZMod 5 := fun i ↦ (i.val : ZMod 5)
    let C : LinearCode (ZMod 5) (Fin 4) := (TauCeti.reedSolomonCode α 2).euclideanDual
    wiretapMinEquivocationBits C 2 (by decide) = 2 * Real.logb 2 5 ∧
      wiretapMinEquivocationBits C 3 (by decide) = Real.logb 2 5 ∧
      wiretapMinEquivocationBits C 4 (by decide) = 0 := by
  intro α C
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  refine ⟨?_, ?_, ?_⟩
  · have h := ozarowWyner_reedSolomon_optimal hα (k := 2) (μ := 2)
      (by omega) (by simp) (by simp)
    norm_num [C, ZMod.card] at h ⊢
    exact h
  · have h := ozarowWyner_reedSolomon_optimal hα (k := 2) (μ := 3)
      (by omega) (by simp) (by simp)
    norm_num [C, ZMod.card] at h ⊢
    exact h
  · have h := ozarowWyner_reedSolomon_optimal hα (k := 2) (μ := 4)
      (by omega) (by simp) (by simp)
    norm_num [C, ZMod.card] at h ⊢
    exact h

/-- Concrete binary witness over `F = ZMod 2`, `ι = Fin 3`, `C = (singleParityCheckCode)⊥`
(so `C⊥` is the `[3, 2, 2]_2` single-parity-check code with `d₁ = 2, d₂ = 3`):
`Δ(C, 1) = 2`, `Δ(C, 2) = 1`, and `Δ(C, 3) = 0`. -/
example :
    let C : LinearCode (ZMod 2) (Fin 3) :=
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual
    wiretapMinEquivocationBits C 1 (by decide) = 2 ∧
      wiretapMinEquivocationBits C 2 (by decide) = 1 ∧
      wiretapMinEquivocationBits C 3 (by decide) = 0 := by
  intro C
  have hdual : C.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :=
    Submodule.euclideanDual_euclideanDual _
  have hdim : Module.finrank (ZMod 2) C.euclideanDual = 2 := by
    rw [hdual]; simp
  have hd1 : TauCeti.generalizedHammingWeight C.euclideanDual 1 = 2 := by
    rw [hdual]
    exact GeneralizedHammingWeight.generalizedHammingWeight_singleParityCheckCode_fin_three_one
  have hd2 : TauCeti.generalizedHammingWeight C.euclideanDual 2 = 3 := by
    rw [hdual]
    exact GeneralizedHammingWeight.generalizedHammingWeight_singleParityCheckCode_fin_three_two
  have hlog2 : Real.logb 2 (Fintype.card (ZMod 2) : ℝ) = 1 := by
    rw [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have h := (wei_wiretapII_equivocation_hierarchy C (μ := 1) (r := 0)
      (by decide) (by omega)).mpr ⟨by simp, by rw [zero_add, hd1]; omega⟩
    rw [hdim, hlog2] at h
    norm_num at h
    exact h
  · have h := (wei_wiretapII_equivocation_hierarchy C (μ := 2) (r := 1)
      (by decide) (by omega)).mpr ⟨by rw [hd1], by rw [show 1 + 1 = 2 by rfl, hd2]; omega⟩
    rw [hdim, hlog2] at h
    norm_num at h
    exact h
  · exact (wei_wiretapII_equivocation_eq_zero_iff C (μ := 3) (by decide)).mpr
      (by rw [hdim, hd2])

/-- Concrete strictly non-MDS binary witness over `F = ZMod 2`, `ι = Fin 4`:
taking `C⊥ = span {(1, 1, 0, 0), (0, 0, 1, 1)}` (`[4, 2, 2]_2`, with `d₁ = 2, d₂ = 4`),
`Δ(C, 1) = 2`, `Δ(C, 2) = 1 < 2 = min(2, 4 - 2)`, `Δ(C, 3) = 1`, and `Δ(C, 4) = 0`. -/
example :
    ∃ C : LinearCode (ZMod 2) (Fin 4),
      Module.finrank (ZMod 2) C.euclideanDual = 2 ∧
      ¬ TauCeti.IsMDS C.euclideanDual ∧
      wiretapMinEquivocationBits C 1 (by decide) = 2 ∧
      wiretapMinEquivocationBits C 2 (by decide) = 1 ∧
      wiretapMinEquivocationBits C 3 (by decide) = 1 ∧
      wiretapMinEquivocationBits C 4 (by decide) = 0 := by
  let v₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  let v₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
  let D : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) ({v₁, v₂} : Set (Fin 4 → ZMod 2))
  let C : LinearCode (ZMod 2) (Fin 4) := D.euclideanDual
  have hdual : C.euclideanDual = D := Submodule.euclideanDual_euclideanDual D
  have hli : LinearIndependent (ZMod 2) ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    fin_cases i
    · simpa [Fin.sum_univ_two, v₁, v₂] using h0
    · simpa [Fin.sum_univ_two, v₁, v₂] using h2
  have hD_span : D = Submodule.span (ZMod 2) (Set.range ![v₁, v₂]) := by
    dsimp only [D]
    congr 1
    ext x
    simp [or_comm]
  have hdimD : Module.finrank (ZMod 2) D = 2 := by
    rw [hD_span, finrank_span_eq_card hli, Fintype.card_fin]
  have hmemD : ∀ x ∈ D, x = 0 ∨ x = v₁ ∨ x = v₂ ∨ x = v₁ + v₂ := by
    intro x hx
    rw [hD_span, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hzmod (c 0) with h0 | h0 <;> rcases hzmod (c 1) with h1 | h1 <;>
      simp [Fin.sum_univ_two, h0, h1]
  have hDne : D ≠ ⊥ := by
    intro hbot
    have hv1 : v₁ ∈ (⊥ : LinearCode (ZMod 2) (Fin 4)) :=
      hbot ▸ Submodule.subset_span (Set.mem_insert v₁ _)
    have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp hv1) 0
    revert h0; decide
  have hdmin : (D : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
    apply le_antisymm
    · have hv1_mem : v₁ ∈ D := Submodule.subset_span (Set.mem_insert v₁ _)
      have hv1_ne : v₁ ≠ 0 := by intro h; have h0 := congrFun h 0; revert h0; decide
      calc
        (D : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ hammingNorm v₁ :=
          Set.hammingMinDist_le_hammingNorm D.zero_mem hv1_mem hv1_ne
        _ = 2 := by decide
    · have hE : D.toAddSubgroup ≠ ⊥ := fun h ↦
        hDne (Submodule.toAddSubgroup_injective (by simpa using h))
      obtain ⟨x, hxE, hx0, hdist⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (E := D.toAddSubgroup) hE
      have hcoe : (D : Set (Fin 4 → ZMod 2)) = (D.toAddSubgroup : Set (Fin 4 → ZMod 2)) := rfl
      rw [hcoe, ← hdist]
      rcases hmemD x hxE with rfl | rfl | rfl | rfl
      · exact absurd rfl hx0
      · decide
      · decide
      · decide
  have hd1 : TauCeti.generalizedHammingWeight D 1 = 2 := by
    rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hDne, hdmin]
  have hsupp : TauCeti.subcodeSupport D = Set.univ := by
    ext i
    simp only [TauCeti.mem_subcodeSupport, Set.mem_univ, iff_true]
    fin_cases i
    · exact ⟨v₁, Submodule.subset_span (by simp), by decide⟩
    · exact ⟨v₁, Submodule.subset_span (by simp), by decide⟩
    · exact ⟨v₂, Submodule.subset_span (by simp), by decide⟩
    · exact ⟨v₂, Submodule.subset_span (by simp), by decide⟩
  have hd2 : TauCeti.generalizedHammingWeight D 2 = 4 := by
    calc
      TauCeti.generalizedHammingWeight D 2
        = TauCeti.generalizedHammingWeight D (Module.finrank (ZMod 2) D) := by rw [hdimD]
      _ = (TauCeti.subcodeSupport D).ncard :=
          TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport D
      _ = 4 := by rw [hsupp]; simp
  have hnotMDS : ¬ TauCeti.IsMDS D := by
    intro hMDS
    have hsing := ((TauCeti.isMDS_def D).mp hMDS).2
    rw [hdimD, hdmin, Fintype.card_fin] at hsing
    omega
  have hlog2 : Real.logb 2 (Fintype.card (ZMod 2) : ℝ) = 1 := by
    rw [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  refine ⟨C, hdual ▸ hdimD, hdual ▸ hnotMDS, ?_, ?_, ?_, ?_⟩
  · have h := (wei_wiretapII_equivocation_hierarchy C (μ := 1) (r := 0)
      (by decide) (by rw [hdual, hdimD]; omega)).mpr ⟨by simp, by rw [hdual, hd1]; omega⟩
    rw [hdual, hdimD, hlog2] at h
    norm_num at h
    exact h
  · have h := (wei_wiretapII_equivocation_hierarchy C (μ := 2) (r := 1)
      (by decide) (by rw [hdual, hdimD]; omega)).mpr
      ⟨by rw [hdual, hd1], by rw [hdual, hd2]; omega⟩
    rw [hdual, hdimD, hlog2] at h
    norm_num at h
    exact h
  · have h := (wei_wiretapII_equivocation_hierarchy C (μ := 3) (r := 1)
      (by decide) (by rw [hdual, hdimD]; omega)).mpr
      ⟨by rw [hdual, hd1]; omega, by rw [hdual, hd2]; omega⟩
    rw [hdual, hdimD, hlog2] at h
    norm_num at h
    exact h
  · exact (wei_wiretapII_equivocation_eq_zero_iff C (μ := 4) (by decide)).mpr
      (by rw [hdual, hdimD, hd2])

/-- Concrete non-vacuity witness for `ozarowWyner_linearHashSmoothing_bridge` over `ZMod 2`,
`m = 1, n = 3, μ = 1`, using the repetition generator `G = [1 1 1]` (dual `[3, 2, 2]_2`). -/
example :
    ∃ (G : Matrix (Fin 1) (Fin 3) (ZMod 2))
      (rep : ((Fin 3 → ZMod 2) ⧸ G.generatedBy) → (Fin 3 → ZMod 2)),
      (∀ s, G.generatedBy.mkQ (rep s) = s) ∧
      ∀ T : Finset (Fin 3), T.card ≤ 1 →
        let _ : Finite ((Fin 3 → ZMod 2) ⧸ G.generatedBy) :=
          Finite.of_surjective G.generatedBy.mkQ (Submodule.mkQ_surjective _)
        let _ : Fintype ((Fin 3 → ZMod 2) ⧸ G.generatedBy) := Fintype.ofFinite _
        let _ : Fintype G.generatedBy := Fintype.ofFinite _
        HasPerfectSecrecy (PMF.uniformFintype ((Fin 3 → ZMod 2) ⧸ G.generatedBy))
            (PMF.uniformFintype G.generatedBy) (cosetWiretapTapEnc G.generatedBy rep T) ∧
          ∀ (z : T → ZMod 2)
            (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin 3 → ZMod 2)) T).support),
            linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin 3 → ZMod 2)) T z hz) G =
              PMF.uniformFintype (Fin 3 → ZMod 2) := by
  let G : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hrep_ex : ∀ s : (Fin 3 → ZMod 2) ⧸ G.generatedBy,
      ∃ x : Fin 3 → ZMod 2, G.generatedBy.mkQ x = s :=
    Submodule.mkQ_surjective G.generatedBy
  let rep : ((Fin 3 → ZMod 2) ⧸ G.generatedBy) → (Fin 3 → ZMod 2) :=
    fun s ↦ (hrep_ex s).choose
  have hrep : ∀ s, G.generatedBy.mkQ (rep s) = s := fun s ↦ (hrep_ex s).choose_spec
  have hdual_eq : G.generatedBy.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
    ext x
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff,
      funext_iff, TauCeti.mem_singleParityCheckCode]
    simp [G, Matrix.mulVec, dotProduct]
  have hCne : G.generatedBy.euclideanDual ≠ ⊥ := by
    rw [hdual_eq]
    intro hbot
    have hx : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
      rw [TauCeti.mem_singleParityCheckCode]
      decide
    rw [hbot, Submodule.mem_bot] at hx
    have h0 := congrFun hx 0
    revert h0; decide
  have hμ : 1 < (G.generatedBy.euclideanDual : Set (Fin 3 → ZMod 2)).hammingMinDist := by
    rw [hdual_eq, TauCeti.hammingMinDist_singleParityCheckCode (by simp)]
    decide
  refine ⟨G, rep, hrep, fun T hT ↦ ?_⟩
  let _ : Finite ((Fin 3 → ZMod 2) ⧸ G.generatedBy) :=
    Finite.of_surjective G.generatedBy.mkQ (Submodule.mkQ_surjective _)
  let _ : Fintype ((Fin 3 → ZMod 2) ⧸ G.generatedBy) := Fintype.ofFinite _
  let _ : Fintype G.generatedBy := Fintype.ofFinite _
  exact ozarowWyner_linearHashSmoothing_bridge G hCne hμ rep hrep T hT

end Witnesses

end PaperLib.InformationTheory.Cryptography.WiretapII

end
