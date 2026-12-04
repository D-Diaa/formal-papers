module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Roberts--Yoshida Global Theta Lifts from $\mathrm{GL}_2 \times \mathrm{GL}_2$ to $\mathrm{GSp}_4$

Algebraic, combinatorial, Euler-factor, inner-product, and Galois-theoretic structure of global
Yoshida theta lifts and Arthur--Langlands packets on $\mathrm{GSp}_4$ attached to pairs of
automorphic representations $(\pi_1, \pi_2)$ of $\mathrm{GL}_2$ sharing a common central character:

1. **Local and global Yoshida packet dichotomy and Hasse--Minkowski parity**:
   Local discrete-series vs split packets (`localYoshidaPkt`), quaternion ramification choices
   (`YoshidaQuatChoice`), local Hasse signs (`hasseSign`), global Hasse product (`globalHasseProd`),
   admissibility (`IsHasseAdmissible`), $\mathbb{F}_2$-linear Arthur forms (`arthurLinearForm`),
   local product size $2^{|S_{\mathrm{disc}}|}$ (`localPacketSubsets`), global packet size
   $2^{|S_{\mathrm{disc}}| - 1}$ (`hasseAdmissibleSubsets`), and split Whittaker uniqueness
   (`whittakerIndicator`, `IsGloballyGeneric`).
2. **Degree-$4$ spinor and degree-$5$ standard Euler polynomial factorizations**:
   Satake quadruples (`YoshidaSatake`, `SameCentralChar`), quadratic factors (`firstEulerPoly`,
   `secondEulerPoly`), spinor traces (`spinorTrace`, `spinorExtTrace`), spinor factorization
   $P_{\mathrm{spin}}(X) = P_1(X) P_2(X)$ (`spinorEulerPoly_eq_mul`), symplectic self-duality
   (`mul_eval_inv_spinorEulerPoly`), Rankin--Selberg contragredient factor (`rankinContraPoly`),
   spin-adjoint factor (`spinAdjointPoly`), and degree-$5$ standard Euler identity
   $P_{\mathrm{std}}(X) = (1 - X) P_{\pi_1 \times \widetilde{\pi}_2}(X)$
   (`stdEulerPoly_eq_one_sub_mul_rankin`), with simple-zero distinguishability vs diagonal
   triple-zero collapse (`not_sq_dvd_stdEulerPoly_of_distinct`,
   `diagonal_three_pow_dvd_stdEulerPoly`).
3. **Whittaker--Bessel pairing, $2 + 2$ symplectic Galois sums, and Hodge--Tate weights**:
   Self-adjoint Hecke orthogonality and Rallis norm positivity (`WhittakerBessel`, `thetaNormSq`),
   $4 \times 4$ block-symplectic Galois matrices (`sympTwo`, `blockDiagFour`, `sympFour`,
   `GaloisBlockPair`, `yoshidaGaloisMat`), reverse characteristic polynomial factorization
   (`charDetTwo`, `charDetFour`), characteristic-zero trace independence, and Siegel Hodge--Tate
   quadruples (`SiegelWeightPair`, `IsYoshidaWeight`, `hodgeTateQuad`).
4. **Closed multi-prime realizations and sharpness obstructions**:
   Explicit ground producers over $\mathbb{Q}$, $\mathbb{C}$, $\mathbb{Z}/5\mathbb{Z}$,
   $\mathbb{Z}/7\mathbb{Z}$, $\mathbb{Z}/11\mathbb{Z}$, and $\mathbb{Z}/13\mathbb{Z}$, together
   with diagonal pole collapse, odd Hasse ramification failure, non-generic definite quaternion
   lifts, unequal-determinant similitude failure, and odd weight-difference parity failure.

## Main declarations

- `YoshidaQuatChoice`, `localYoshidaPkt`, `hasseSign`, `globalHasseProd`, `IsHasseAdmissible`,
  `arthurLinearForm`, `localPacketSubsets`, `hasseAdmissibleSubsets`, `whittakerIndicator`,
  `IsGloballyGeneric`
- `YoshidaSatake`, `SameCentralChar`, `firstEulerPoly`, `secondEulerPoly`, `spinorTrace`,
  `spinorExtTrace`, `spinorEulerPoly`, `rankinContraPoly`, `spinAdjointPoly`, `stdEulerPoly`
- `WhittakerBessel`, `thetaNormSq`, `sympTwo`, `blockDiagFour`, `sympFour`, `GaloisBlockPair`,
  `yoshidaGaloisMat`, `charDetTwo`, `charDetFour`, `SiegelWeightPair`, `IsYoshidaWeight`,
  `hodgeTateQuad`
- `dyadicQuatSplit`, `dyadicQuatDefinite`, `quarticQuatBessel`, `oddRamifiedChoice`,
  `weilFiveSatake`, `weilSevenSatake`, `satakeModEleven`, `satakeModThirteen`, `diagFiveSatake`,
  `besselPairFive`, `besselPairSeven`, `heckeOpFive`, `heckeOpSeven`, `galoisRatFive`,
  `galoisCpxSeven`, `galoisModFive`, `galoisModSeven`, `mismatchDetPair`, `siegelFourTwo`,
  `siegelSixTwo`, `oddDiffWeight`

## References

- H. Yoshida, *Siegel's modular forms and the arithmetic of quadratic forms*, Invent. Math. **60**
  (1980), 193--248, Theorems 2 and 6.
- B. Roberts, *Global $L$-packets for $\mathrm{GSp}(2)$ and theta lifts*, Doc. Math. **6** (2001),
  247--314, Theorem 8.5, and *Nonvanishing of global theta lifts from orthogonal groups*, J. Amer.
  Math. Soc. **14** (2001), 127--179.
- W. T. Gan and S. Takeda, *The local Langlands conjecture for $\mathrm{GSp}(4)$*, Ann. of Math.
  (2) **173** (2011), 1841--1882, Section 12.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.Automorphic.RobertsYoshidaPkt

/-! ### 1. Local and Global Yoshida Packets, Hasse--Minkowski Parity, and Arthur Characters -/

/-- Local Yoshida packet indicator at place `v`: `{0, 1}` in `ZMod 2` inside `discSet`, else `{0}`.
-/
def localYoshidaPkt {ι : Type*} [DecidableEq ι] (discSet : Finset ι) (v : ι) : Finset (ZMod 2) :=
  if v ∈ discSet then {0, 1} else {0}

/-- The split generic local theta lift `0 : ZMod 2` belongs to every local Yoshida packet. -/
@[scoped simp]
theorem mem_localYoshidaPkt_zero {ι : Type*} [DecidableEq ι] (discSet : Finset ι) (v : ι) :
    (0 : ZMod 2) ∈ localYoshidaPkt discSet v := by
  unfold localYoshidaPkt
  split_ifs
  · exact Finset.mem_insert_self 0 {1}
  · exact Finset.mem_singleton_self 0

/-- At a joint discrete-series place `v ∈ discSet`, the local Yoshida packet has size `2`. -/
theorem card_localYoshidaPkt_of_mem {ι : Type*} [DecidableEq ι] {discSet : Finset ι} {v : ι}
    (hv : v ∈ discSet) : (localYoshidaPkt discSet v).card = 2 := by
  simp only [localYoshidaPkt, hv, ↓reduceIte]
  decide

/-- Outside the joint discrete-series locus `discSet`, the local Yoshida packet is a singleton. -/
@[scoped simp]
theorem card_localYoshidaPkt_of_not_mem {ι : Type*} [DecidableEq ι] {discSet : Finset ι} {v : ι}
    (hv : v ∉ discSet) : (localYoshidaPkt discSet v).card = 1 := by
  simp only [localYoshidaPkt, hv, ↓reduceIte]
  exact Finset.card_singleton 0

/-- Joint discrete-series locus `discPlaces` and quaternion ramification subset `ramPlaces`. -/
structure YoshidaQuatChoice (ι : Type*) where
  /-- Finite set of places where both $\mathrm{GL}_2$ inputs lie in the discrete series. -/
  discPlaces : Finset ι
  /-- Finite set of places where the chosen quaternion algebra $B_v$ is nonsplit. -/
  ramPlaces : Finset ι

/-- Local Hasse invariant $\varepsilon(B_v) \in \{\pm 1\} \subseteq \mathbb{Z}$ at place `v`. -/
def hasseSign {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) (v : ι) : ℤ :=
  if v ∈ Q.ramPlaces then -1 else 1

/-- At any ramified place `v ∈ Q.ramPlaces`, the local Hasse invariant equals `-1`. -/
@[scoped simp]
theorem hasseSign_of_mem {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) {v : ι}
    (hv : v ∈ Q.ramPlaces) : hasseSign Q v = -1 := by
  simp [hasseSign, hv]

/-- At any unramified place `v ∉ Q.ramPlaces`, the local Hasse invariant equals `+1`. -/
@[scoped simp]
theorem hasseSign_of_not_mem {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) {v : ι}
    (hv : v ∉ Q.ramPlaces) : hasseSign Q v = 1 := by
  simp [hasseSign, hv]

/-- Global Hasse--Hilbert sign product $\prod_{v \in S_{\mathrm{disc}}} \varepsilon(B_v)$. -/
def globalHasseProd {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) : ℤ :=
  ∏ v ∈ Q.discPlaces, hasseSign Q v

/-- Hasse--Minkowski global quaternion admissibility (`ramPlaces ⊆ discPlaces` and even size). -/
def IsHasseAdmissible {ι : Type*} (Q : YoshidaQuatChoice ι) : Prop :=
  Q.ramPlaces ⊆ Q.discPlaces ∧ Even Q.ramPlaces.card

private theorem prod_hasseSign_eq_neg_one_pow {ι : Type*} [DecidableEq ι]
    (Q : YoshidaQuatChoice ι) (hsub : Q.ramPlaces ⊆ Q.discPlaces) :
    globalHasseProd Q = (-1 : ℤ) ^ Q.ramPlaces.card := by
  unfold globalHasseProd
  have hfilter : Q.discPlaces.filter (fun v ↦ v ∈ Q.ramPlaces) = Q.ramPlaces := by
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv ↦ hsub hv
  rw [← Finset.prod_filter_mul_prod_filter_not Q.discPlaces (fun v ↦ v ∈ Q.ramPlaces)]
  have hram : ∏ v ∈ Q.discPlaces.filter (fun v ↦ v ∈ Q.ramPlaces), hasseSign Q v =
      (-1 : ℤ) ^ Q.ramPlaces.card := by
    rw [hfilter]
    calc
      ∏ v ∈ Q.ramPlaces, hasseSign Q v = ∏ _v ∈ Q.ramPlaces, (-1 : ℤ) :=
        Finset.prod_congr rfl fun v hv ↦ hasseSign_of_mem Q hv
      _ = (-1 : ℤ) ^ Q.ramPlaces.card := Finset.prod_const (-1 : ℤ)
  have hsplit : ∏ v ∈ Q.discPlaces.filter (fun v ↦ v ∉ Q.ramPlaces), hasseSign Q v = 1 :=
    Finset.prod_eq_one fun v hv ↦ hasseSign_of_not_mem Q (Finset.mem_filter.mp hv).2
  rw [hram, hsplit, mul_one]

/-- Under `Q.ramPlaces ⊆ Q.discPlaces`, `IsHasseAdmissible Q` holds iff `globalHasseProd Q = 1`. -/
theorem isHasseAdmissible_iff_hasseProd_one {ι : Type*} [DecidableEq ι]
    {Q : YoshidaQuatChoice ι} (hsub : Q.ramPlaces ⊆ Q.discPlaces) :
    IsHasseAdmissible Q ↔ globalHasseProd Q = 1 := by
  rw [prod_hasseSign_eq_neg_one_pow Q hsub]
  unfold IsHasseAdmissible
  constructor
  · rintro ⟨_, heven⟩
    exact heven.neg_one_pow
  · intro hpow
    refine ⟨hsub, ?_⟩
    by_contra hodd
    have hneg : (-1 : ℤ) ^ Q.ramPlaces.card = -1 :=
      (Nat.not_even_iff_odd.mp hodd).neg_one_pow
    linarith

/-- $\mathbb{F}_2$-linear Arthur sign functional on $(\mathbb{Z}/2\mathbb{Z})^{S_{\mathrm{disc}}}$.
-/
def arthurLinearForm {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) :
    (Q.discPlaces → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun s := ∑ v : Q.discPlaces, if (v : ι) ∈ Q.ramPlaces then s v else 0
  map_add' s₁ s₂ := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rfl
    · simp
  map_smul' c s := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rfl
    · simp

/-- Subsets of `S` induce equal Arthur linear forms if and only if the subsets coincide. -/
theorem arthurLinearForm_eq_iff {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {A B : Finset ι} (hA : A ⊆ S) (hB : B ⊆ S) :
    arthurLinearForm ⟨S, A⟩ = arthurLinearForm ⟨S, B⟩ ↔ A = B := by
  constructor
  · intro hEq
    ext x
    by_cases hx : x ∈ S
    · let x₀ : S := ⟨x, hx⟩
      let ind : S → ZMod 2 := fun v ↦ if v = x₀ then 1 else 0
      have hval := LinearMap.congr_fun hEq ind
      have eval_ind : ∀ R : Finset ι,
          arthurLinearForm ⟨S, R⟩ ind = if x ∈ R then (1 : ZMod 2) else 0 := by
        intro R
        change (∑ v : S, if (v : ι) ∈ R then ind v else 0) = if x ∈ R then 1 else 0
        have hsum : (∑ v : S, if (v : ι) ∈ R then ind v else 0) =
            ∑ v : S, if v = x₀ then (if x ∈ R then (1 : ZMod 2) else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvx : v = x₀
          · subst hvx
            simp [ind, x₀]
          · simp [ind, hvx]
        rw [hsum, Finset.sum_ite_eq' Finset.univ x₀]
        simp
      rw [eval_ind A, eval_ind B] at hval
      by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        · exact iff_of_true hxA hxB
        · simp [hxA, hxB] at hval
      · by_cases hxB : x ∈ B
        · simp [hxA, hxB] at hval
        · exact iff_of_false hxA hxB
    · exact iff_of_false (fun h ↦ hx (hA h)) (fun h ↦ hx (hB h))
  · intro hAB
    subst hAB
    rfl

/-- Full local product packet of all subsets $S_B \subseteq S_{\mathrm{disc}}$. -/
def localPacketSubsets {ι : Type*} (discSet : Finset ι) : Finset (Finset ι) :=
  discSet.powerset

/-- Exact cardinality $2^{|S_{\mathrm{disc}}|}$ of the local product Yoshida packet. -/
theorem card_localPacketSubsets {ι : Type*} (discSet : Finset ι) :
    (localPacketSubsets discSet).card = 2 ^ discSet.card :=
  Finset.card_powerset discSet

/-- Global Hasse-admissible subset family $\{S_B \subseteq S_{\mathrm{disc}} \mid
\mathrm{Even}(|S_B|)\}$. -/
def hasseAdmissibleSubsets {ι : Type*} (discSet : Finset ι) : Finset (Finset ι) :=
  discSet.powerset.filter (fun T ↦ Even T.card)

/-- The split configuration $S_B = \emptyset$ always belongs to `hasseAdmissibleSubsets`. -/
@[scoped simp]
theorem empty_mem_hasseAdmissibleSubsets {ι : Type*} (discSet : Finset ι) :
    ∅ ∈ hasseAdmissibleSubsets discSet := by
  unfold hasseAdmissibleSubsets
  rw [Finset.mem_filter]
  exact ⟨Finset.empty_mem_powerset discSet, Even.zero⟩

private def togglePlace {ι : Type*} [DecidableEq ι] (v₀ : ι) (T : Finset ι) : Finset ι :=
  if v₀ ∈ T then T.erase v₀ else insert v₀ T

private theorem togglePlace_involutive {ι : Type*} [DecidableEq ι] (v₀ : ι) (T : Finset ι) :
    togglePlace v₀ (togglePlace v₀ T) = T := by
  unfold togglePlace
  by_cases h : v₀ ∈ T
  · have hnot : v₀ ∉ T.erase v₀ := Finset.notMem_erase v₀ T
    simp only [h, ↓reduceIte, hnot]
    exact Finset.insert_erase h
  · have hmem : v₀ ∈ insert v₀ T := Finset.mem_insert_self v₀ T
    simp only [h, ↓reduceIte, hmem]
    exact Finset.erase_insert h

private theorem togglePlace_mem_powerset {ι : Type*} [DecidableEq ι] {S T : Finset ι} {v₀ : ι}
    (hv₀ : v₀ ∈ S) (hT : T ∈ S.powerset) : togglePlace v₀ T ∈ S.powerset := by
  rw [Finset.mem_powerset] at hT ⊢
  unfold togglePlace
  split_ifs
  · exact (Finset.erase_subset v₀ T).trans hT
  · exact Finset.insert_subset hv₀ hT

private theorem even_card_togglePlace_iff {ι : Type*} [DecidableEq ι] (v₀ : ι) (T : Finset ι) :
    Even (togglePlace v₀ T).card ↔ ¬ Even T.card := by
  unfold togglePlace
  by_cases h : v₀ ∈ T
  · simp only [h, ↓reduceIte]
    have hcard : (T.erase v₀).card + 1 = T.card := Finset.card_erase_add_one h
    rw [← hcard, Nat.even_add_one, Classical.not_not]
  · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem h]
    exact Nat.even_add_one

/-- Roberts's global packet cardinality formula: when $1 \le |S_{\mathrm{disc}}|$, exactly
$2^{|S_{\mathrm{disc}}| - 1}$ subsets $S_B \subseteq S_{\mathrm{disc}}$ are Hasse-admissible. -/
theorem card_hasseAdmissibleSubsets {ι : Type*} (discSet : Finset ι)
    (hcard : 1 ≤ discSet.card) :
    (hasseAdmissibleSubsets discSet).card = 2 ^ (discSet.card - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  let evenF := hasseAdmissibleSubsets discSet
  let oddF := discSet.powerset.filter (fun T ↦ ¬ Even T.card)
  have hsum : evenF.card + oddF.card = 2 ^ discSet.card := by
    dsimp [evenF, oddF, hasseAdmissibleSubsets]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hbij : evenF.card = oddF.card := by
    refine Finset.card_bij (fun T _ ↦ togglePlace v₀ T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter]
      refine ⟨togglePlace_mem_powerset hv₀ (Finset.mem_filter.mp hT).1, ?_⟩
      exact fun hE ↦ (even_card_togglePlace_iff v₀ T).mp hE (Finset.mem_filter.mp hT).2
    · intro T₁ _ T₂ _ hEq
      have h1 := congrArg (togglePlace v₀) hEq
      rwa [togglePlace_involutive, togglePlace_involutive] at h1
    · intro U hU
      refine ⟨togglePlace v₀ U, ?_, togglePlace_involutive v₀ U⟩
      change togglePlace v₀ U ∈ discSet.powerset.filter (fun T ↦ Even T.card)
      rw [Finset.mem_filter]
      exact ⟨togglePlace_mem_powerset hv₀ (Finset.mem_filter.mp hU).1,
        (even_card_togglePlace_iff v₀ U).mpr (Finset.mem_filter.mp hU).2⟩
  have hpow : 2 ^ discSet.card = 2 ^ (discSet.card - 1) * 2 := by
    have hexp : discSet.card = (discSet.card - 1) + 1 := (Nat.sub_add_cancel hcard).symm
    conv_lhs => rw [hexp]
    rw [pow_succ]
  change evenF.card = 2 ^ (discSet.card - 1)
  omega

/-- Global Whittaker genericity indicator (`1` iff $S_B = \emptyset$, else `0`). -/
def whittakerIndicator {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) : ℕ :=
  if Q.ramPlaces = ∅ then 1 else 0

/-- Globally Whittaker-generic predicate (`IsHasseAdmissible Q ∧ whittakerIndicator Q = 1`). -/
def IsGloballyGeneric {ι : Type*} [DecidableEq ι] (Q : YoshidaQuatChoice ι) : Prop :=
  IsHasseAdmissible Q ∧ whittakerIndicator Q = 1

/-- Uniqueness of the split Whittaker-generic lift `{∅}` inside `hasseAdmissibleSubsets`. -/
theorem filter_generic_hasseAdmissibleSubsets {ι : Type*} [DecidableEq ι] (discSet : Finset ι) :
    (hasseAdmissibleSubsets discSet).filter
        (fun T ↦ whittakerIndicator ⟨discSet, T⟩ = 1) = {∅} := by
  ext T
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hInd⟩
    by_cases hT : T = ∅
    · exact hT
    · simp [whittakerIndicator, hT] at hInd
  · intro hT
    subst hT
    exact ⟨empty_mem_hasseAdmissibleSubsets discSet, rfl⟩

/-! ### 2. Degree-$4$ Spinor and Degree-$5$ Standard Euler Polynomial Factorizations -/

/-- Unramified Satake quadruple $(\alpha_1, \beta_1, \alpha_2, \beta_2)$ with common unit
central-character scalar `centralUnit` ($\omega \in R^\times$). -/
structure YoshidaSatake (R : Type*) [CommRing R] where
  /-- First Satake parameter $\alpha_1$ of $\pi_1$. -/
  alphaOne : R
  /-- Second Satake parameter $\beta_1$ of $\pi_1$. -/
  betaOne : R
  /-- First Satake parameter $\alpha_2$ of $\pi_2$. -/
  alphaTwo : R
  /-- Second Satake parameter $\beta_2$ of $\pi_2$. -/
  betaTwo : R
  /-- Invertible common central-character scalar $\omega \in R^\times$. -/
  centralUnit : Rˣ

/-- Equal central-character relation $\alpha_1 \beta_1 = \omega$ and $\alpha_2 \beta_2 = \omega$. -/
def SameCentralChar {R : Type*} [CommRing R] (S : YoshidaSatake R) : Prop :=
  S.alphaOne * S.betaOne = (S.centralUnit : R) ∧ S.alphaTwo * S.betaTwo = (S.centralUnit : R)

/-- Inverse $\mathrm{GL}_2$ Euler polynomial $P_1(X) = (1 - \alpha_1 X)(1 - \beta_1 X)$. -/
noncomputable def firstEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  (1 - C S.alphaOne * X) * (1 - C S.betaOne * X)

/-- Inverse $\mathrm{GL}_2$ Euler polynomial $P_2(X) = (1 - \alpha_2 X)(1 - \beta_2 X)$. -/
noncomputable def secondEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  (1 - C S.alphaTwo * X) * (1 - C S.betaTwo * X)

/-- Quadratic expansion $P_1(X) = 1 - (\alpha_1 + \beta_1) X + \omega X^2$ under `SameCentralChar`.
-/
theorem firstEulerPoly_eq_quad {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) :
    firstEulerPoly S = 1 - C (S.alphaOne + S.betaOne) * X + C (S.centralUnit : R) * X ^ 2 := by
  unfold firstEulerPoly
  have h1 : C (S.centralUnit : R) = C S.alphaOne * C S.betaOne := by rw [← map_mul, hS.1]
  rw [map_add, h1]
  ring

/-- Quadratic expansion $P_2(X) = 1 - (\alpha_2 + \beta_2) X + \omega X^2$ under `SameCentralChar`.
-/
theorem secondEulerPoly_eq_quad {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) :
    secondEulerPoly S = 1 - C (S.alphaTwo + S.betaTwo) * X + C (S.centralUnit : R) * X ^ 2 := by
  unfold secondEulerPoly
  have h2 : C (S.centralUnit : R) = C S.alphaTwo * C S.betaTwo := by rw [← map_mul, hS.2]
  rw [map_add, h2]
  ring

/-- Degree-$4$ spinor Frobenius trace $(\alpha_1 + \beta_1) + (\alpha_2 + \beta_2)$. -/
def spinorTrace {R : Type*} [CommRing R] (S : YoshidaSatake R) : R :=
  (S.alphaOne + S.betaOne) + (S.alphaTwo + S.betaTwo)

/-- Second exterior spinor trace $2 \omega + (\alpha_1 + \beta_1)(\alpha_2 + \beta_2)$. -/
def spinorExtTrace {R : Type*} [CommRing R] (S : YoshidaSatake R) : R :=
  2 * (S.centralUnit : R) + (S.alphaOne + S.betaOne) * (S.alphaTwo + S.betaTwo)

/-- Under `SameCentralChar S`, `spinorExtTrace S` equals the elementary symmetric quadratic sum. -/
theorem spinorExtTrace_eq_elemSymm {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) :
    spinorExtTrace S = S.alphaOne * S.betaOne + S.alphaTwo * S.betaTwo +
      (S.alphaOne + S.betaOne) * (S.alphaTwo + S.betaTwo) := by
  unfold spinorExtTrace
  rw [hS.1, hS.2]
  ring

/-- Self-dual degree-$4$ spinor Euler polynomial
$P_{\mathrm{spin}}(X) = 1 - t_1 X + t_2 X^2 - \omega t_1 X^3 + \omega^2 X^4$. -/
noncomputable def spinorEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  1 - C (spinorTrace S) * X + C (spinorExtTrace S) * X ^ 2 -
    C ((S.centralUnit : R) * spinorTrace S) * X ^ 3 + C ((S.centralUnit : R) ^ 2) * X ^ 4

/-- Yoshida's spinor Euler factorization $P_{\mathrm{spin}}(X) = P_1(X) P_2(X)$ in `Polynomial R`.
-/
theorem spinorEulerPoly_eq_mul {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) : spinorEulerPoly S = firstEulerPoly S * secondEulerPoly S := by
  rw [firstEulerPoly_eq_quad hS, secondEulerPoly_eq_quad hS]
  unfold spinorEulerPoly spinorTrace spinorExtTrace
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Over any nontrivial commutative ring `R`, `spinorEulerPoly S` has exact polynomial degree `4`.
-/
theorem degree_spinorEulerPoly {R : Type*} [CommRing R] [Nontrivial R] (S : YoshidaSatake R) :
    (spinorEulerPoly S).degree = 4 := by
  refine degree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · unfold spinorEulerPoly
    compute_degree!
  · unfold spinorEulerPoly
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
    exact Units.ne_zero (S.centralUnit ^ 2)

/-- Symplectic functional self-duality $u^4 \omega^2 P_{\mathrm{spin}}((\omega u)^{-1}) =
P_{\mathrm{spin}}(u)$ for every unit $u \in R^\times$. -/
theorem mul_eval_inv_spinorEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) (u : Rˣ) :
    (u : R) ^ 4 * (S.centralUnit : R) ^ 2 *
        (spinorEulerPoly S).eval (↑((S.centralUnit * u)⁻¹) : R) =
      (spinorEulerPoly S).eval (u : R) := by
  unfold spinorEulerPoly
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  have hinv : (S.centralUnit : R) * (u : R) * (↑((S.centralUnit * u)⁻¹) : R) = 1 := by
    exact_mod_cast Units.mul_inv (S.centralUnit * u)
  set y : R := (↑((S.centralUnit * u)⁻¹) : R)
  set w : R := (S.centralUnit : R)
  set x : R := (u : R)
  linear_combination
    (-spinorTrace S * x ^ 3 * w + spinorExtTrace S * x ^ 2 * (1 + w * x * y) -
      spinorTrace S * x * (1 + w * x * y + w ^ 2 * x ^ 2 * y ^ 2) +
      (1 + w * x * y + w ^ 2 * x ^ 2 * y ^ 2 + w ^ 3 * x ^ 3 * y ^ 3)) * hinv

/-- Degree-$4$ Rankin--Selberg contragredient Euler polynomial $P_{\pi_1 \times \widetilde{\pi}_2}$.
-/
noncomputable def rankinContraPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  let winv : R := (↑S.centralUnit⁻¹ : R)
  (1 - C (S.alphaOne * S.betaTwo * winv) * X) * (1 - C (S.alphaOne * S.alphaTwo * winv) * X) *
    (1 - C (S.betaOne * S.betaTwo * winv) * X) * (1 - C (S.betaOne * S.alphaTwo * winv) * X)

/-- Palindromic degree-$4$ spin-adjoint polynomial in the Hecke traces $a_1, a_2$ and $\omega^{-1}$.
-/
noncomputable def spinAdjointPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  let a₁ : R := S.alphaOne + S.betaOne
  let a₂ : R := S.alphaTwo + S.betaTwo
  let winv : R := (↑S.centralUnit⁻¹ : R)
  1 - C (a₁ * a₂ * winv) * X + C ((a₁ ^ 2 + a₂ ^ 2) * winv - 2) * X ^ 2 -
    C (a₁ * a₂ * winv) * X ^ 3 + X ^ 4

/-- Degree-$5$ standard $\mathrm{GSp}_4$ Euler polynomial $(1 - X) P_{\mathrm{spin\text{-}adj}}(X)$.
-/
noncomputable def stdEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) : Polynomial R :=
  (1 - X) * spinAdjointPoly S

/-- Exact identity `spinAdjointPoly S = rankinContraPoly S` under `SameCentralChar S`. -/
theorem spinAdjointPoly_eq_rankinContraPoly {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) : spinAdjointPoly S = rankinContraPoly S := by
  set winv : R := (↑S.centralUnit⁻¹ : R)
  have hw : (S.centralUnit : R) * winv = 1 := Units.mul_inv S.centralUnit
  have hC1 : C S.alphaOne * C S.betaOne * C winv = 1 := by
    rw [← map_mul, ← map_mul, hS.1, hw, map_one]
  have hC2 : C S.alphaTwo * C S.betaTwo * C winv = 1 := by
    rw [← map_mul, ← map_mul, hS.2, hw, map_one]
  unfold spinAdjointPoly rankinContraPoly
  dsimp only
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  set a1 : Polynomial R := C S.alphaOne
  set b1 : Polynomial R := C S.betaOne
  set a2 : Polynomial R := C S.alphaTwo
  set b2 : Polynomial R := C S.betaTwo
  set wi : Polynomial R := C winv
  have quadA : (1 - a1 * b2 * wi * X) * (1 - a1 * a2 * wi * X) =
      1 - a1 * (a2 + b2) * wi * X + a1 ^ 2 * wi * X ^ 2 := by
    linear_combination a1 ^ 2 * wi * X ^ 2 * hC2
  have quadB : (1 - b1 * b2 * wi * X) * (1 - b1 * a2 * wi * X) =
      1 - b1 * (a2 + b2) * wi * X + b1 ^ 2 * wi * X ^ 2 := by
    linear_combination b1 ^ 2 * wi * X ^ 2 * hC2
  rw [quadA, mul_assoc (1 - a1 * (a2 + b2) * wi * X + a1 ^ 2 * wi * X ^ 2), quadB]
  linear_combination
    ((2 - (a2 + b2) ^ 2 * wi) * X ^ 2 + (a1 + b1) * (a2 + b2) * wi * X ^ 3 -
      (1 + a1 * b1 * wi) * X ^ 4) * hC1

/-- Standard Euler polynomial factorization $P_{\mathrm{std}}(X) = (1 - X)
P_{\pi_1 \times \widetilde{\pi}_2}(X)$ in `Polynomial R`. -/
theorem stdEulerPoly_eq_one_sub_mul_rankin {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) : stdEulerPoly S = (1 - X) * rankinContraPoly S := by
  unfold stdEulerPoly
  rw [spinAdjointPoly_eq_rankinContraPoly hS]

/-- Over any nontrivial commutative ring `R`, `stdEulerPoly S` has exact polynomial degree `5`. -/
theorem degree_stdEulerPoly {R : Type*} [CommRing R] [Nontrivial R] (S : YoshidaSatake R) :
    (stdEulerPoly S).degree = 5 := by
  refine degree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · unfold stdEulerPoly spinAdjointPoly
    dsimp only
    compute_degree!
  · unfold stdEulerPoly spinAdjointPoly
    dsimp only
    set p : R := (S.alphaOne + S.betaOne) * (S.alphaTwo + S.betaTwo) * (↑S.centralUnit⁻¹ : R)
    set q : R := ((S.alphaOne + S.betaOne) ^ 2 + (S.alphaTwo + S.betaTwo) ^ 2) *
      (↑S.centralUnit⁻¹ : R) - 2
    have hexp : (1 - (X : Polynomial R)) * (1 - C p * X + C q * X ^ 2 - C p * X ^ 3 + X ^ 4) =
        1 - C (1 + p) * X + C (p + q) * X ^ 2 - C (q + p) * X ^ 3 +
          C (1 + p) * X ^ 4 - X ^ 5 := by
      simp only [map_add, map_one]
      ring
    rw [hexp]
    simp only [coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num

/-- Evaluating `rankinContraPoly S` at $X = 1$ yields $((a_1 - a_2)^2) \omega^{-1}$. -/
theorem eval_one_rankinContraPoly {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) :
    (rankinContraPoly S).eval 1 =
      ((S.alphaOne + S.betaOne) - (S.alphaTwo + S.betaTwo)) ^ 2 * (↑S.centralUnit⁻¹ : R) := by
  rw [← spinAdjointPoly_eq_rankinContraPoly hS]
  unfold spinAdjointPoly
  dsimp only
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- The degree-$5$ standard Euler polynomial always vanishes at $X = 1$. -/
@[scoped simp]
theorem eval_one_stdEulerPoly {R : Type*} [CommRing R] (S : YoshidaSatake R) :
    (stdEulerPoly S).eval 1 = 0 := by
  unfold stdEulerPoly
  simp

private theorem mul_one_sub_X_cancel {R : Type*} [CommRing R] {F G : Polynomial R}
    (h : (1 - X) * F = (1 - X) * G) : F = G := by
  ext n
  induction n with
  | zero =>
    have h0 := congrArg (fun P ↦ P.coeff 0) h
    simpa [mul_comm (1 - (X : Polynomial R)), sub_mul] using h0
  | succ k ih =>
    have hk := congrArg (fun P ↦ P.coeff (k + 1)) h
    simp only [sub_mul, one_mul, X_mul, coeff_sub, coeff_mul_X] at hk
    linear_combination hk + ih

/-- Roberts's simple-zero criterion at $X = 1$: over an integral domain `R`, if `SameCentralChar S`
holds and $\alpha_1 \notin \{\alpha_2, \beta_2\}$, then $(1 - X) \mid P_{\mathrm{std}}(X)$ while
$(1 - X)^2 \nmid P_{\mathrm{std}}(X)$. -/
theorem not_sq_dvd_stdEulerPoly_of_distinct {R : Type*} [CommRing R] [IsDomain R]
    {S : YoshidaSatake R} (hS : SameCentralChar S)
    (hneA : S.alphaOne ≠ S.alphaTwo) (hneB : S.alphaOne ≠ S.betaTwo) :
    (1 - X) ∣ stdEulerPoly S ∧ ¬ ((1 - X) ^ 2 ∣ stdEulerPoly S) := by
  refine ⟨⟨spinAdjointPoly S, rfl⟩, ?_⟩
  rintro ⟨Q, hQ⟩
  rw [stdEulerPoly_eq_one_sub_mul_rankin hS, sq, mul_assoc] at hQ
  have hEval := congrArg (Polynomial.eval 1) (mul_one_sub_X_cancel hQ)
  rw [eval_one_rankinContraPoly hS] at hEval
  simp only [eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul] at hEval
  have hProdId : (S.alphaOne - S.alphaTwo) * (S.alphaOne - S.betaTwo) =
      S.alphaOne * ((S.alphaOne + S.betaOne) - (S.alphaTwo + S.betaTwo)) := by
    linear_combination -hS.1 + hS.2
  have hSqZero : ((S.alphaOne + S.betaOne) - (S.alphaTwo + S.betaTwo)) ^ 2 = 0 :=
    (mul_eq_zero.mp hEval).resolve_right (Units.ne_zero S.centralUnit⁻¹)
  rw [sq] at hSqZero
  have hDiffZero : (S.alphaOne + S.betaOne) - (S.alphaTwo + S.betaTwo) = 0 :=
    (mul_eq_zero.mp hSqZero).elim id id
  rw [hDiffZero, mul_zero] at hProdId
  rcases mul_eq_zero.mp hProdId with h1 | h2
  · exact hneA (sub_eq_zero.mp h1)
  · exact hneB (sub_eq_zero.mp h2)

/-- Diagonal Rankin--Selberg pole obstruction ($\pi_1 \simeq \pi_2$): when
$(\alpha_1, \beta_1) = (\alpha_2, \beta_2)$ and `SameCentralChar S` holds, $(1 - X)^3$ divides
`stdEulerPoly S` in `Polynomial R`. -/
theorem diagonal_three_pow_dvd_stdEulerPoly {R : Type*} [CommRing R] {S : YoshidaSatake R}
    (hS : SameCentralChar S) (hA : S.alphaOne = S.alphaTwo) (hB : S.betaOne = S.betaTwo) :
    (1 - X) ^ 3 ∣ stdEulerPoly S := by
  rw [stdEulerPoly_eq_one_sub_mul_rankin hS]
  unfold rankinContraPoly
  dsimp only
  set winv : R := (↑S.centralUnit⁻¹ : R)
  have hw : (S.centralUnit : R) * winv = 1 := Units.mul_inv S.centralUnit
  have h1 : S.alphaOne * S.betaTwo * winv = 1 := by rw [← hB, hS.1, hw]
  have h4 : S.betaOne * S.alphaTwo * winv = 1 := by
    rw [← hA, mul_comm S.betaOne S.alphaOne, hS.1, hw]
  rw [h1, h4]
  refine ⟨(1 - C (S.alphaOne * S.alphaTwo * winv) * X) *
      (1 - C (S.betaOne * S.betaTwo * winv) * X), ?_⟩
  simp only [map_one, one_mul]
  ring

/-! ### 3. Whittaker--Bessel Pairing, $2 + 2$ Symplectic Galois Sums, and Hodge--Tate Weights -/

/-- Bilinear Whittaker--Petersson pairing on `Fin 2 → R` with two cuspidal vectors and Hecke pairs.
-/
structure WhittakerBessel (R : Type*) [CommRing R] where
  /-- Symmetric Whittaker--Petersson bilinear pairing on `Fin 2 → R`. -/
  gramMap : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R
  /-- First cuspidal test vector $f_1 \in R^2$. -/
  cuspOne : Fin 2 → R
  /-- Second cuspidal test vector $f_2 \in R^2$. -/
  cuspTwo : Fin 2 → R
  /-- Hecke eigenvalue pair $(a_{v_0}(\pi_1), a_{v_1}(\pi_1))$ of the first form. -/
  traceOne : Fin 2 → R
  /-- Hecke eigenvalue pair $(a_{v_0}(\pi_2), a_{v_1}(\pi_2))$ of the second form. -/
  traceTwo : Fin 2 → R

/-- Rallis--Roberts weighted norm functional
$\langle f_1, f_1 \rangle \langle f_2, f_2 \rangle (a_{v_0}(\pi_1) - a_{v_0}(\pi_2))^2$. -/
def thetaNormSq {R : Type*} [CommRing R] (W : WhittakerBessel R) : R :=
  W.gramMap W.cuspOne W.cuspOne * W.gramMap W.cuspTwo W.cuspTwo *
    (W.traceOne 0 - W.traceTwo 0) ^ 2

/-- Self-adjoint Hecke orthogonality and linear independence of distinct cuspidal eigenvectors. -/
theorem cusp_linearIndependent_of_hecke_sep {R : Type*} [CommRing R] [IsDomain R]
    (W : WhittakerBessel R) (T : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (i : Fin 2)
    (hSymm : ∀ u v, W.gramMap (T u) v = W.gramMap u (T v))
    (hEig1 : T W.cuspOne = W.traceOne i • W.cuspOne)
    (hEig2 : T W.cuspTwo = W.traceTwo i • W.cuspTwo)
    (hNorm1 : W.gramMap W.cuspOne W.cuspOne ≠ 0) (hNorm2 : W.gramMap W.cuspTwo W.cuspTwo ≠ 0)
    (hSep : W.traceOne i ≠ W.traceTwo i) :
    W.gramMap W.cuspOne W.cuspTwo = 0 ∧ LinearIndependent R ![W.cuspOne, W.cuspTwo] := by
  have hOrth : W.gramMap W.cuspOne W.cuspTwo = 0 := by
    have hPair := hSymm W.cuspOne W.cuspTwo
    rw [hEig1, hEig2, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hPair
    have hSub : (W.traceOne i - W.traceTwo i) * W.gramMap W.cuspOne W.cuspTwo = 0 := by
      linear_combination hPair
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hSep)
  have hOrthSymm : W.gramMap W.cuspTwo W.cuspOne = 0 := by
    have hPair := hSymm W.cuspTwo W.cuspOne
    rw [hEig2, hEig1, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hPair
    have hSub : (W.traceTwo i - W.traceOne i) * W.gramMap W.cuspTwo W.cuspOne = 0 := by
      linear_combination hPair
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hSep.symm)
  refine ⟨hOrth, Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  fin_cases j
  · have hTest1 := congrArg (fun u ↦ W.gramMap u W.cuspOne) hg
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, smul_eq_mul, hOrthSymm, mul_zero, add_zero] at hTest1
    exact (mul_eq_zero.mp hTest1).resolve_right hNorm1
  · have hTest2 := congrArg (fun u ↦ W.gramMap u W.cuspTwo) hg
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, smul_eq_mul, hOrth, mul_zero, zero_add] at hTest2
    exact (mul_eq_zero.mp hTest2).resolve_right hNorm2

/-- Strict positivity `0 < thetaNormSq W` from positive self-pairings and separated Hecke traces. -/
theorem thetaNormSq_pos_of_sep {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WhittakerBessel R} (h1 : 0 < W.gramMap W.cuspOne W.cuspOne)
    (h2 : 0 < W.gramMap W.cuspTwo W.cuspTwo) (hSep : W.traceOne 0 ≠ W.traceTwo 0) :
    0 < thetaNormSq W :=
  mul_pos (mul_pos h1 h2) (pow_two_pos_of_ne_zero (sub_ne_zero.mpr hSep))

/-- Standard $2 \times 2$ alternating symplectic matrix $J_2 = \mathrm{of}\,![![0, 1], ![-1, 0]]$.
-/
def sympTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Every $2 \times 2$ matrix $A \in M_2(R)$ satisfies $A^\top J_2 A = (\det A) \cdot J_2$. -/
theorem transpose_mul_sympTwo_mul {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * sympTwo R * A = A.det • sympTwo R := by
  refine Matrix.ext (forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_))
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sympTwo]
    ring
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sympTwo]
    ring
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sympTwo]
    ring
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sympTwo]
    ring

/-- Block-diagonal $4 \times 4$ matrix $\mathrm{diag}(A, B) \in M_4(R)$ from $A, B \in M_2(R)$. -/
def blockDiagFour {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![A 0 0, A 0 1, 0, 0], ![A 1 0, A 1 1, 0, 0],
              ![0, 0, B 0 0, B 0 1], ![0, 0, B 1 0, B 1 1]]

private theorem forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem blockDiagFour_smul {R : Type*} [CommRing R] (c : R)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    blockDiagFour (c • A) (c • B) = c • blockDiagFour A B := by
  refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
  · exact forall_fin_four (by simp [blockDiagFour]) (by simp [blockDiagFour])
      (by simp [blockDiagFour]) (by simp [blockDiagFour])
  · exact forall_fin_four (by simp [blockDiagFour]) (by simp [blockDiagFour])
      (by simp [blockDiagFour]) (by simp [blockDiagFour])
  · exact forall_fin_four (by simp [blockDiagFour]) (by simp [blockDiagFour])
      (by simp [blockDiagFour]) (by simp [blockDiagFour])
  · exact forall_fin_four (by simp [blockDiagFour]) (by simp [blockDiagFour])
      (by simp [blockDiagFour]) (by simp [blockDiagFour])

/-- Block-diagonal embedding preserves the multiplicative identity $\mathrm{diag}(I_2, I_2) = I_4$.
-/
@[scoped simp]
theorem blockDiagFour_one (R : Type*) [CommRing R] :
    blockDiagFour (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R) =
      (1 : Matrix (Fin 4) (Fin 4) R) :=
  Matrix.ext (forall_fin_four (forall_fin_four rfl rfl rfl rfl)
    (forall_fin_four rfl rfl rfl rfl) (forall_fin_four rfl rfl rfl rfl)
    (forall_fin_four rfl rfl rfl rfl))

/-- Block-diagonal $4 \times 4$ multiplication law $\mathrm{diag}(A_1 A_2, B_1 B_2) =
\mathrm{diag}(A_1, B_1) \mathrm{diag}(A_2, B_2)$. -/
theorem blockDiagFour_mul {R : Type*} [CommRing R] (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiagFour (A₁ * A₂) (B₁ * B₂) = blockDiagFour A₁ B₁ * blockDiagFour A₂ B₂ := by
  refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
  · exact forall_fin_four
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
  · exact forall_fin_four
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
  · exact forall_fin_four
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
  · exact forall_fin_four
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])
      (by simp [blockDiagFour, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two])

private theorem blockDiagFour_transpose {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (blockDiagFour A B).transpose = blockDiagFour A.transpose B.transpose := by
  refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
  · exact forall_fin_four rfl rfl rfl rfl
  · exact forall_fin_four rfl rfl rfl rfl
  · exact forall_fin_four rfl rfl rfl rfl
  · exact forall_fin_four rfl rfl rfl rfl

/-- Four-dimensional block-symplectic form $J_{2,2} = \mathrm{diag}(J_2, J_2) \in M_4(R)$. -/
def sympFour (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  blockDiagFour (sympTwo R) (sympTwo R)

/-- Skew-symmetry $(J_{2,2})^\top = -J_{2,2}$ and square $J_{2,2}^2 = -I_4$ of `sympFour R`. -/
theorem sympFour_skew_and_sq (R : Type*) [CommRing R] :
    (sympFour R).transpose = -sympFour R ∧
      sympFour R * sympFour R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  have hSkew2 : (sympTwo R).transpose = (-1 : R) • sympTwo R :=
    Matrix.ext (forall_fin_two (forall_fin_two (by simp [sympTwo]) (by simp [sympTwo]))
      (forall_fin_two (by simp [sympTwo]) (by simp [sympTwo])))
  have hSq2 : sympTwo R * sympTwo R = (-1 : R) • (1 : Matrix (Fin 2) (Fin 2) R) :=
    Matrix.ext (forall_fin_two
      (forall_fin_two (by simp [sympTwo, Matrix.mul_apply, Fin.sum_univ_two])
        (by simp [sympTwo, Matrix.mul_apply, Fin.sum_univ_two]))
      (forall_fin_two (by simp [sympTwo, Matrix.mul_apply, Fin.sum_univ_two])
        (by simp [sympTwo, Matrix.mul_apply, Fin.sum_univ_two])))
  constructor
  · unfold sympFour
    rw [blockDiagFour_transpose, hSkew2, blockDiagFour_smul, neg_one_smul]
  · unfold sympFour
    rw [← blockDiagFour_mul, hSq2, blockDiagFour_smul, blockDiagFour_one, neg_one_smul]

/-- Pair of $2 \times 2$ Galois blocks $(\rho_1(g), \rho_2(g))$ and candidate similitude $\mu(g)$.
-/
structure GaloisBlockPair (R : Type*) [CommRing R] where
  /-- First $2$-dimensional Galois block $\rho_1(g) \in M_2(R)$. -/
  firstMat : Matrix (Fin 2) (Fin 2) R
  /-- Second $2$-dimensional Galois block $\rho_2(g) \in M_2(R)$. -/
  secondMat : Matrix (Fin 2) (Fin 2) R
  /-- Target symplectic similitude multiplier $\mu(g) \in R$. -/
  similitude : R

/-- Concrete $4 \times 4$ reducible Yoshida Galois matrix $\mathrm{diag}(\rho_1(g), \rho_2(g))$. -/
def yoshidaGaloisMat {R : Type*} [CommRing R] (G : GaloisBlockPair R) : Matrix (Fin 4) (Fin 4) R :=
  blockDiagFour G.firstMat G.secondMat

/-- Exact similitude equivalence: $\rho_{\mathrm{Yosh}}^\top J_{2,2} \rho_{\mathrm{Yosh}} =
\mu J_{2,2}$ iff $\det \rho_1 = \mu$ and $\det \rho_2 = \mu$. -/
theorem yoshidaGaloisMat_preserves_sympFour {R : Type*} [CommRing R] (G : GaloisBlockPair R) :
    (yoshidaGaloisMat G).transpose * sympFour R * yoshidaGaloisMat G =
        G.similitude • sympFour R ↔
      G.firstMat.det = G.similitude ∧ G.secondMat.det = G.similitude := by
  unfold yoshidaGaloisMat sympFour
  rw [blockDiagFour_transpose, ← blockDiagFour_mul, ← blockDiagFour_mul,
    transpose_mul_sympTwo_mul, transpose_mul_sympTwo_mul]
  constructor
  · intro hEq
    have h01 := congrArg (fun M ↦ M 0 1) hEq
    have h23 := congrArg (fun M ↦ M 2 3) hEq
    change G.firstMat.det * 1 = G.similitude * 1 at h01
    change G.secondMat.det * 1 = G.similitude * 1 at h23
    rw [mul_one, mul_one] at h01 h23
    exact ⟨h01, h23⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, blockDiagFour_smul]

/-- Trace additivity $\mathrm{tr}(\rho_{\mathrm{Yosh}}(g)) = \mathrm{tr}(\rho_1(g)) +
\mathrm{tr}(\rho_2(g))$. -/
theorem trace_yoshidaGaloisMat {R : Type*} [CommRing R] (G : GaloisBlockPair R) :
    (yoshidaGaloisMat G).trace = G.firstMat.trace + G.secondMat.trace := by
  unfold yoshidaGaloisMat blockDiagFour
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two]
  change G.firstMat 0 0 + G.firstMat 1 1 + G.secondMat 0 0 + G.secondMat 1 1 =
    (G.firstMat 0 0 + G.firstMat 1 1) + (G.secondMat 0 0 + G.secondMat 1 1)
  ring

private theorem det_fin_four_upper_zero {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) :
    M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h02, h03]
  simp only [mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have e00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have e01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have e02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have e10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have e12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have s0 : (0 : Fin 3).succ = 1 := rfl
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  simp only [Matrix.submatrix_apply, e00, e01, e02, e10, e11, e12, s0, s1, s2, h12, h13,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  ring

/-- Determinant multiplicativity $\det(\mathrm{diag}(A, B)) = (\det A)(\det B)$ on $M_4(R)$. -/
theorem det_blockDiagFour {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (blockDiagFour A B).det = A.det * B.det := by
  rw [det_fin_four_upper_zero (blockDiagFour A B) rfl rfl rfl rfl,
    Matrix.det_fin_two, Matrix.det_fin_two]
  rfl

/-- Reverse $2 \times 2$ characteristic polynomial $\det(I_2 - X A) \in R[X]$. -/
noncomputable def charDetTwo {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Polynomial R :=
  ((1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) - (X : Polynomial R) • A.map C).det

/-- Reverse $4 \times 4$ characteristic polynomial $\det(I_4 - X M) \in R[X]$. -/
noncomputable def charDetFour {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Polynomial R :=
  ((1 : Matrix (Fin 4) (Fin 4) (Polynomial R)) - (X : Polynomial R) • M.map C).det

/-- Explicit quadratic formula $\det(I_2 - X A) = 1 - (\mathrm{tr}\, A) X + (\det A) X^2$. -/
theorem charDetTwo_eq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    charDetTwo A = 1 - C A.trace * X + C A.det * X ^ 2 := by
  unfold charDetTwo
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
    Matrix.one_apply_ne Fin.zero_ne_one.symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_add, map_sub, map_mul]
  ring

/-- Characteristic polynomial factorization $\det(I_4 - X \mathrm{diag}(A, B)) =
\det(I_2 - X A) \det(I_2 - X B)$ in `Polynomial R`. -/
theorem charDetFour_blockDiagFour {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    charDetFour (blockDiagFour A B) = charDetTwo A * charDetTwo B := by
  unfold charDetFour charDetTwo
  have hSub : ∀ (P₁ P₂ Q₁ Q₂ : Matrix (Fin 2) (Fin 2) (Polynomial R)),
      blockDiagFour P₁ Q₁ - blockDiagFour P₂ Q₂ = blockDiagFour (P₁ - P₂) (Q₁ - Q₂) := by
    intro P₁ P₂ Q₁ Q₂
    refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
    · exact forall_fin_four rfl rfl (sub_zero 0) (sub_zero 0)
    · exact forall_fin_four rfl rfl (sub_zero 0) (sub_zero 0)
    · exact forall_fin_four (sub_zero 0) (sub_zero 0) rfl rfl
    · exact forall_fin_four (sub_zero 0) (sub_zero 0) rfl rfl
  have hMapC : (blockDiagFour A B).map C = blockDiagFour (A.map C) (B.map C) := by
    refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
    · exact forall_fin_four rfl rfl (map_zero C) (map_zero C)
    · exact forall_fin_four rfl rfl (map_zero C) (map_zero C)
    · exact forall_fin_four (map_zero C) (map_zero C) rfl rfl
    · exact forall_fin_four (map_zero C) (map_zero C) rfl rfl
  rw [hMapC, ← blockDiagFour_smul, ← blockDiagFour_one (Polynomial R), hSub, det_blockDiagFour]

/-- Galois-to-automorphic spinor matching $\det(I_4 - X \rho_{\mathrm{Yosh}}) = P_{\mathrm{spin}}$.
-/
theorem charDetFour_eq_spinorEulerPoly {R : Type*} [CommRing R]
    (G : GaloisBlockPair R) {S : YoshidaSatake R} (hS : SameCentralChar S)
    (htr1 : G.firstMat.trace = S.alphaOne + S.betaOne)
    (htr2 : G.secondMat.trace = S.alphaTwo + S.betaTwo)
    (hdet1 : G.firstMat.det = (S.centralUnit : R))
    (hdet2 : G.secondMat.det = (S.centralUnit : R)) :
    charDetFour (yoshidaGaloisMat G) = spinorEulerPoly S := by
  unfold yoshidaGaloisMat
  rw [charDetFour_blockDiagFour, charDetTwo_eq, charDetTwo_eq, htr1, htr2, hdet1, hdet2,
    spinorEulerPoly_eq_mul hS, firstEulerPoly_eq_quad hS, secondEulerPoly_eq_quad hS]

/-- Linear independence of $2$-dimensional Frobenius trace characters over a characteristic-zero
integral domain `K` once traces separate at a single element `v`. -/
theorem trace_linearIndependent_of_trace_ne {K ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (ρ₁ ρ₂ : ι → Matrix (Fin 2) (Fin 2) K) (e v : ι) (he₁ : ρ₁ e = 1) (he₂ : ρ₂ e = 1)
    (hsep : (ρ₁ v).trace ≠ (ρ₂ v).trace) :
    LinearIndependent K ![fun x ↦ (ρ₁ x).trace, fun x ↦ (ρ₂ x).trace] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hAtE := congrFun hc e
  have hAtV := congrFun hc v
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, he₁, he₂, Matrix.trace_one, Fintype.card_fin] at hAtE hAtV
  have hMul : (c 0 + c 1) * (2 : K) = 0 := by linear_combination hAtE
  have hc1 : c 1 = -c 0 :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hMul).resolve_right (by norm_num : (2 : K) ≠ 0))
  rw [hc1] at hAtV
  have hDiff : c 0 * ((ρ₁ v).trace - (ρ₂ v).trace) = 0 := by linear_combination hAtV
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hDiff).resolve_right (sub_ne_zero.mpr hsep)
  fin_cases i
  · exact hc0
  · change c 1 = 0
    rw [hc1, hc0, neg_zero]

/-- Classical elliptic weight pair $(k_1, k_2)$ indexing an archimedean Siegel Yoshida lift. -/
structure SiegelWeightPair where
  /-- Larger elliptic modular weight $k_1$. -/
  highWeight : ℕ
  /-- Smaller elliptic modular weight $k_2$. -/
  lowWeight : ℕ

/-- Admissibility condition $2 \le k_2 < k_1$ with explicit parity guard `Even (k₁ - k₂)`. -/
def IsYoshidaWeight (W : SiegelWeightPair) : Prop :=
  2 ≤ W.lowWeight ∧ W.lowWeight < W.highWeight ∧ Even (W.highWeight - W.lowWeight)

/-- Canonical ordered Hodge--Tate quadruple $(0, (k_1 - k_2)/2, (k_1 + k_2)/2 - 1, k_1 - 1)$. -/
def hodgeTateQuad (W : SiegelWeightPair) : Fin 4 → ℕ :=
  ![0, (W.highWeight - W.lowWeight) / 2, (W.highWeight + W.lowWeight) / 2 - 1, W.highWeight - 1]

/-- Strict monotonicity and Hodge--Tate self-duality $h_0 + h_3 = h_1 + h_2 = k_1 - 1$. -/
theorem strictMono_and_duality_hodgeTateQuad {W : SiegelWeightPair} (hW : IsYoshidaWeight W) :
    StrictMono (hodgeTateQuad W) ∧
      hodgeTateQuad W 0 + hodgeTateQuad W 3 = W.highWeight - 1 ∧
      hodgeTateQuad W 1 + hodgeTateQuad W 2 = W.highWeight - 1 := by
  rcases hW with ⟨hlow, hlt, ⟨m, hm⟩⟩
  have h01 : hodgeTateQuad W 0 < hodgeTateQuad W 1 := by
    change 0 < (W.highWeight - W.lowWeight) / 2
    omega
  have h12 : hodgeTateQuad W 1 < hodgeTateQuad W 2 := by
    change (W.highWeight - W.lowWeight) / 2 < (W.highWeight + W.lowWeight) / 2 - 1
    omega
  have h23 : hodgeTateQuad W 2 < hodgeTateQuad W 3 := by
    change (W.highWeight + W.lowWeight) / 2 - 1 < W.highWeight - 1
    omega
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, by simp [hodgeTateQuad], ?_⟩
  · intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
  · change (W.highWeight - W.lowWeight) / 2 + ((W.highWeight + W.lowWeight) / 2 - 1) =
        W.highWeight - 1
    omega

/-! ### 4. Closed Multi-Prime Ground Realizations and Sharpness Obstructions -/

/-- Split global quaternion datum at $S_{\mathrm{disc}} = \{2, 3\}$ with $S_B = \emptyset$. -/
def dyadicQuatSplit : YoshidaQuatChoice ℕ := ⟨{2, 3}, ∅⟩

/-- Definite quaternion datum at $S_{\mathrm{disc}} = \{2, 3\}$ ramified at $S_B = \{2, 3\}$. -/
def dyadicQuatDefinite : YoshidaQuatChoice ℕ := ⟨{2, 3}, {2, 3}⟩

/-- Four-prime discrete-series datum $S_{\mathrm{disc}} = \{2, 3, 5, 7\}$ ramified at $\{2, 5\}$.
-/
def quarticQuatBessel : YoshidaQuatChoice ℕ := ⟨{2, 3, 5, 7}, {2, 5}⟩

/-- Odd-ramification datum $S_{\mathrm{disc}} = \{0, 1\}$, $S_B = \{0\}$ failing Hasse parity. -/
def oddRamifiedChoice : YoshidaQuatChoice ℕ := ⟨{0, 1}, {0}⟩

/-- Field evaluation, global Whittaker genericity, and packet count $2$ for `dyadicQuatSplit`. -/
theorem dyadicQuatSplit_generic_and_card :
    dyadicQuatSplit.discPlaces = {2, 3} ∧ dyadicQuatSplit.ramPlaces = ∅ ∧
      IsGloballyGeneric dyadicQuatSplit ∧
      (hasseAdmissibleSubsets dyadicQuatSplit.discPlaces).card = 2 := by
  refine ⟨rfl, rfl, ⟨⟨Finset.empty_subset {2, 3}, Even.zero⟩, by decide⟩, ?_⟩
  have hcard : dyadicQuatSplit.discPlaces.card = 2 := by decide
  rw [card_hasseAdmissibleSubsets dyadicQuatSplit.discPlaces (by omega), hcard]
  rfl

/-- Sharpness realization: `dyadicQuatDefinite` is Hasse-admissible yet non-generic. -/
theorem dyadicQuatDefinite_admissible_nonGeneric :
    dyadicQuatDefinite.discPlaces = {2, 3} ∧ dyadicQuatDefinite.ramPlaces = {2, 3} ∧
      IsHasseAdmissible dyadicQuatDefinite ∧ whittakerIndicator dyadicQuatDefinite = 0 :=
  ⟨rfl, rfl, ⟨Finset.Subset.refl {2, 3}, by decide⟩, by decide⟩

/-- Field evaluation, Hasse admissibility, and packet count $8$ for `quarticQuatBessel`. -/
theorem quarticQuatBessel_admissible_and_card :
    quarticQuatBessel.discPlaces = {2, 3, 5, 7} ∧ quarticQuatBessel.ramPlaces = {2, 5} ∧
      IsHasseAdmissible quarticQuatBessel ∧
      (hasseAdmissibleSubsets quarticQuatBessel.discPlaces).card = 8 := by
  refine ⟨rfl, rfl, ⟨by decide, by decide⟩, ?_⟩
  have hcard : quarticQuatBessel.discPlaces.card = 4 := by decide
  rw [card_hasseAdmissibleSubsets quarticQuatBessel.discPlaces (by omega), hcard]
  rfl

/-- Field evaluation and Hasse product `-1` for `oddRamifiedChoice`. -/
theorem oddRamifiedChoice_hasseProd :
    oddRamifiedChoice.discPlaces = {0, 1} ∧ oddRamifiedChoice.ramPlaces = {0} ∧
      globalHasseProd oddRamifiedChoice = -1 :=
  ⟨rfl, rfl, by decide⟩

/-- Sharpness obstruction: `oddRamifiedChoice` fails Hasse--Minkowski parity. -/
theorem oddRamifiedChoice_hasse_obstruction : ¬ IsHasseAdmissible oddRamifiedChoice :=
  fun ⟨_, hEven⟩ ↦ Nat.not_even_one ((by decide : oddRamifiedChoice.ramPlaces.card = 1) ▸ hEven)

/-- Rational Satake quadruple with $\omega = 5$, $(\alpha_1, \beta_1) = (1, 5)$, and
$(\alpha_2, \beta_2) = (-1, -5)$. -/
def weilFiveSatake : YoshidaSatake ℚ :=
  ⟨1, 5, -1, -5, Units.mkOfMulEqOne 5 (1 / 5) (by norm_num)⟩

/-- Rational Satake quadruple with $\omega = 7$, $(\alpha_1, \beta_1) = (2, 7 / 2)$, and
$(\alpha_2, \beta_2) = (1, 7)$. -/
def weilSevenSatake : YoshidaSatake ℚ :=
  ⟨2, 7 / 2, 1, 7, Units.mkOfMulEqOne 7 (1 / 7) (by norm_num)⟩

/-- Modulo-$11$ Satake quadruple with $\omega = 5$, $(\alpha_1, \beta_1) = (1, 5)$, and
$(\alpha_2, \beta_2) = (2, 8)$. -/
def satakeModEleven : YoshidaSatake (ZMod 11) :=
  ⟨1, 5, 2, 8, Units.mkOfMulEqOne 5 9 (by decide)⟩

/-- Modulo-$13$ Satake quadruple with $\omega = 7$, $(\alpha_1, \beta_1) = (1, 7)$, and
$(\alpha_2, \beta_2) = (3, 11)$. -/
def satakeModThirteen : YoshidaSatake (ZMod 13) :=
  ⟨1, 7, 3, 11, Units.mkOfMulEqOne 7 2 (by decide)⟩

/-- Diagonal Satake quadruple $(\alpha_1, \beta_1) = (\alpha_2, \beta_2) = (1, 5)$ over $\mathbb{Q}$
realizing the Rankin--Selberg double-pole cuspidality obstruction. -/
def diagFiveSatake : YoshidaSatake ℚ :=
  ⟨1, 5, 1, 5, Units.mkOfMulEqOne 5 (1 / 5) (by norm_num)⟩

/-- Equal central-character witness for `weilFiveSatake` over $\mathbb{Q}$. -/
theorem sameCentralChar_weilFive : SameCentralChar weilFiveSatake :=
  ⟨by norm_num [weilFiveSatake], by norm_num [weilFiveSatake]⟩

/-- Field verification, spinor trace, and simple-zero criterion for `weilFiveSatake`. -/
theorem weilFiveSatake_verified :
    (weilFiveSatake.alphaOne, weilFiveSatake.betaOne,
      weilFiveSatake.alphaTwo, weilFiveSatake.betaTwo,
      (weilFiveSatake.centralUnit : ℚ)) = (1, 5, -1, -5, 5) ∧
      spinorTrace weilFiveSatake = 0 ∧ ¬ ((1 - X) ^ 2 ∣ stdEulerPoly weilFiveSatake) :=
  ⟨rfl, by norm_num [spinorTrace, weilFiveSatake],
    (not_sq_dvd_stdEulerPoly_of_distinct sameCentralChar_weilFive
      (by norm_num [weilFiveSatake]) (by norm_num [weilFiveSatake])).2⟩

/-- Field verification, second exterior trace, and Rankin--Selberg value at $X = 1$ for
`weilSevenSatake`. -/
theorem weilSevenSatake_verified :
    SameCentralChar weilSevenSatake ∧
      (weilSevenSatake.alphaOne, weilSevenSatake.betaOne,
        weilSevenSatake.alphaTwo, weilSevenSatake.betaTwo,
        (weilSevenSatake.centralUnit : ℚ)) = (2, 7 / 2, 1, 7, 7) ∧
      spinorExtTrace weilSevenSatake = 58 ∧
      (rankinContraPoly weilSevenSatake).eval 1 = 25 / 28 := by
  have hS : SameCentralChar weilSevenSatake :=
    ⟨by norm_num [weilSevenSatake], by norm_num [weilSevenSatake]⟩
  refine ⟨hS, rfl, by norm_num [spinorExtTrace, weilSevenSatake], ?_⟩
  rw [eval_one_rankinContraPoly hS]
  have hinv : (↑weilSevenSatake.centralUnit⁻¹ : ℚ) = 1 / 7 := rfl
  rw [hinv]
  norm_num [weilSevenSatake]

/-- Modular central-character and field verification for `satakeModEleven` over `ZMod 11`. -/
theorem satakeModEleven_verified :
    SameCentralChar satakeModEleven ∧
      (satakeModEleven.alphaOne, satakeModEleven.betaOne,
        satakeModEleven.alphaTwo, satakeModEleven.betaTwo,
        (satakeModEleven.centralUnit : ZMod 11)) = (1, 5, 2, 8, 5) ∧
      spinorTrace satakeModEleven = 5 :=
  ⟨⟨by decide, by decide⟩, rfl, by decide⟩

/-- Modular central-character and field verification for `satakeModThirteen` over `ZMod 13`. -/
theorem satakeModThirteen_verified :
    SameCentralChar satakeModThirteen ∧
      (satakeModThirteen.alphaOne, satakeModThirteen.betaOne,
        satakeModThirteen.alphaTwo, satakeModThirteen.betaTwo,
        (satakeModThirteen.centralUnit : ZMod 13)) = (1, 7, 3, 11, 7) ∧
      spinorTrace satakeModThirteen = 9 :=
  ⟨⟨by decide, by decide⟩, rfl, by decide⟩

/-- Sharpness obstruction (diagonal collapse): `(1 - X) ^ 3 ∣ stdEulerPoly diagFiveSatake`. -/
theorem diagFiveSatake_triple_zero_obstruction :
    SameCentralChar diagFiveSatake ∧
      (diagFiveSatake.alphaOne, diagFiveSatake.betaOne,
        diagFiveSatake.alphaTwo, diagFiveSatake.betaTwo,
        (diagFiveSatake.centralUnit : ℚ)) = (1, 5, 1, 5, 5) ∧
      (rankinContraPoly diagFiveSatake).eval 1 = 0 ∧
      (1 - X) ^ 3 ∣ stdEulerPoly diagFiveSatake := by
  have hS : SameCentralChar diagFiveSatake :=
    ⟨by norm_num [diagFiveSatake], by norm_num [diagFiveSatake]⟩
  refine ⟨hS, rfl, ?_, diagonal_three_pow_dvd_stdEulerPoly hS rfl rfl⟩
  rw [eval_one_rankinContraPoly hS]
  norm_num [diagFiveSatake]

/-- First rational Whittaker--Bessel datum with Gram form
$2 u_0 v_0 + u_0 v_1 + u_1 v_0 + 3 u_1 v_1$. -/
def besselPairFive : WhittakerBessel ℚ where
  gramMap := LinearMap.mk₂ ℚ
    (fun u v ↦ 2 * u 0 * v 0 + (u 0 * v 1 + u 1 * v 0) + 3 * u 1 * v 1)
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  cuspOne := ![3, 0]
  cuspTwo := ![-1, 2]
  traceOne := ![4, 1]
  traceTwo := ![-2, 5]

/-- Non-scalar self-adjoint Hecke operator $(4 u_0 + 3 u_1, -2 u_1)$ for `besselPairFive`. -/
def heckeOpFive : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun u := ![4 * u 0 + 3 * u 1, -2 * u 1]
  map_add' u v := by
    ext i
    fin_cases i
    · change 4 * (u 0 + v 0) + 3 * (u 1 + v 1) = (4 * u 0 + 3 * u 1) + (4 * v 0 + 3 * v 1)
      ring
    · change -2 * (u 1 + v 1) = -2 * u 1 + -2 * v 1
      ring
  map_smul' c u := by
    ext i
    fin_cases i
    · change 4 * (c * u 0) + 3 * (c * u 1) = c * (4 * u 0 + 3 * u 1)
      ring
    · change -2 * (c * u 1) = c * (-2 * u 1)
      ring

/-- Second rational Whittaker--Bessel datum with Gram form
$5 u_0 v_0 - u_0 v_1 - u_1 v_0 + 2 u_1 v_1$. -/
def besselPairSeven : WhittakerBessel ℚ where
  gramMap := LinearMap.mk₂ ℚ
    (fun u v ↦ 5 * u 0 * v 0 - (u 0 * v 1 + u 1 * v 0) + 2 * u 1 * v 1)
    (fun u₁ u₂ v ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun r u v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
  cuspOne := ![1, 0]
  cuspTwo := ![1, 5]
  traceOne := ![7, 2]
  traceTwo := ![-3, 6]

/-- Non-scalar self-adjoint Hecke operator $(7 u_0 - 2 u_1, -3 u_1)$ for `besselPairSeven`. -/
def heckeOpSeven : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun u := ![7 * u 0 - 2 * u 1, -3 * u 1]
  map_add' u v := by
    ext i
    fin_cases i
    · change 7 * (u 0 + v 0) - 2 * (u 1 + v 1) = (7 * u 0 - 2 * u 1) + (7 * v 0 - 2 * v 1)
      ring
    · change -3 * (u 1 + v 1) = -3 * u 1 + -3 * v 1
      ring
  map_smul' c u := by
    ext i
    fin_cases i
    · change 7 * (c * u 0) - 2 * (c * u 1) = c * (7 * u 0 - 2 * u 1)
      ring
    · change -3 * (c * u 1) = c * (-3 * u 1)
      ring

/-- Eigenvector, linear independence, and Rallis norm `6480` verification for `besselPairFive`. -/
theorem besselPairFive_verified :
    heckeOpFive besselPairFive.cuspOne = besselPairFive.traceOne 0 • besselPairFive.cuspOne ∧
      heckeOpFive besselPairFive.cuspTwo = besselPairFive.traceTwo 0 • besselPairFive.cuspTwo ∧
      LinearIndependent ℚ ![besselPairFive.cuspOne, besselPairFive.cuspTwo] ∧
      thetaNormSq besselPairFive = 6480 := by
  have hEig1 : heckeOpFive besselPairFive.cuspOne =
      besselPairFive.traceOne 0 • besselPairFive.cuspOne :=
    funext (forall_fin_two (by norm_num [heckeOpFive, besselPairFive])
      (by norm_num [heckeOpFive, besselPairFive]))
  have hEig2 : heckeOpFive besselPairFive.cuspTwo =
      besselPairFive.traceTwo 0 • besselPairFive.cuspTwo :=
    funext (forall_fin_two (by norm_num [heckeOpFive, besselPairFive])
      (by norm_num [heckeOpFive, besselPairFive]))
  have hSymm : ∀ u v,
      besselPairFive.gramMap (heckeOpFive u) v = besselPairFive.gramMap u (heckeOpFive v) := by
    intro u v
    simp only [besselPairFive, heckeOpFive, LinearMap.mk₂_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hLI := (cusp_linearIndependent_of_hecke_sep besselPairFive heckeOpFive 0 hSymm hEig1 hEig2
    (by norm_num [besselPairFive]) (by norm_num [besselPairFive])
    (by norm_num [besselPairFive])).2
  exact ⟨hEig1, hEig2, hLI, by norm_num [thetaNormSq, besselPairFive]⟩

/-- Eigenvector, orthogonality, and Rallis norm `22500` verification for `besselPairSeven`. -/
theorem besselPairSeven_verified :
    heckeOpSeven besselPairSeven.cuspOne = besselPairSeven.traceOne 0 • besselPairSeven.cuspOne ∧
      heckeOpSeven besselPairSeven.cuspTwo = besselPairSeven.traceTwo 0 • besselPairSeven.cuspTwo ∧
      besselPairSeven.gramMap besselPairSeven.cuspOne besselPairSeven.cuspTwo = 0 ∧
      thetaNormSq besselPairSeven = 22500 := by
  have hEig1 : heckeOpSeven besselPairSeven.cuspOne =
      besselPairSeven.traceOne 0 • besselPairSeven.cuspOne :=
    funext (forall_fin_two (by norm_num [heckeOpSeven, besselPairSeven])
      (by norm_num [heckeOpSeven, besselPairSeven]))
  have hEig2 : heckeOpSeven besselPairSeven.cuspTwo =
      besselPairSeven.traceTwo 0 • besselPairSeven.cuspTwo :=
    funext (forall_fin_two (by norm_num [heckeOpSeven, besselPairSeven])
      (by norm_num [heckeOpSeven, besselPairSeven]))
  exact ⟨hEig1, hEig2, by norm_num [besselPairSeven], by norm_num [thetaNormSq, besselPairSeven]⟩

/-- Non-scalar rational $2 + 2$ symplectic Galois block pair with similitude $\mu = 5$. -/
def galoisRatFive : GaloisBlockPair ℚ :=
  ⟨Matrix.of ![![2, 1], ![-1, 2]], Matrix.of ![![1, 2], ![-2, 1]], 5⟩

/-- Non-scalar complex $2 + 2$ symplectic Galois block pair over $\mathbb{C}$ with $\mu = 7$. -/
noncomputable def galoisCpxSeven : GaloisBlockPair ℂ :=
  ⟨Matrix.of ![![2 + Complex.I, 1], ![-2, 2 - Complex.I]],
   Matrix.of ![![3, Complex.I], ![-2 * Complex.I, 3]], 7⟩

/-- Non-scalar modulo-$5$ symplectic Galois block pair with similitude $\mu = 3$. -/
def galoisModFive : GaloisBlockPair (ZMod 5) :=
  ⟨Matrix.of ![![2, 1], ![1, 2]], Matrix.of ![![1, 3], ![2, 4]], 3⟩

/-- Non-scalar modulo-$7$ symplectic Galois block pair with similitude $\mu = 4$. -/
def galoisModSeven : GaloisBlockPair (ZMod 7) :=
  ⟨Matrix.of ![![3, 1], ![2, 2]], Matrix.of ![![1, 2], ![3, 3]], 4⟩

/-- Mismatched-determinant Galois block pair ($\det \rho_1 = 6 \ne 5 = \det \rho_2$). -/
def mismatchDetPair : GaloisBlockPair ℚ :=
  ⟨Matrix.of ![![2, 1], ![-2, 2]], Matrix.of ![![1, 2], ![-2, 1]], 6⟩

/-- Similitude preservation, trace `6`, and determinant `25` for `galoisRatFive`. -/
theorem galoisRatFive_symplectic_verified :
    galoisRatFive.similitude = 5 ∧
      (yoshidaGaloisMat galoisRatFive).transpose * sympFour ℚ * yoshidaGaloisMat galoisRatFive =
        galoisRatFive.similitude • sympFour ℚ ∧
      (yoshidaGaloisMat galoisRatFive).trace = 6 ∧
      (yoshidaGaloisMat galoisRatFive).det = 25 := by
  refine ⟨rfl, (yoshidaGaloisMat_preserves_sympFour galoisRatFive).mpr
      ⟨by norm_num [galoisRatFive, Matrix.det_fin_two],
       by norm_num [galoisRatFive, Matrix.det_fin_two]⟩, ?_, ?_⟩
  · rw [trace_yoshidaGaloisMat]
    norm_num [galoisRatFive, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · unfold yoshidaGaloisMat
    rw [det_blockDiagFour]
    norm_num [galoisRatFive, Matrix.det_fin_two]

/-- Similitude preservation, trace `10`, and determinant `49` for `galoisCpxSeven` over
$\mathbb{C}$. -/
theorem galoisCpxSeven_symplectic_verified :
    galoisCpxSeven.similitude = 7 ∧
      (yoshidaGaloisMat galoisCpxSeven).transpose * sympFour ℂ * yoshidaGaloisMat galoisCpxSeven =
        galoisCpxSeven.similitude • sympFour ℂ ∧
      (yoshidaGaloisMat galoisCpxSeven).trace = 10 ∧
      (yoshidaGaloisMat galoisCpxSeven).det = 49 := by
  have hdet1 : galoisCpxSeven.firstMat.det = 7 := by
    rw [Matrix.det_fin_two]
    dsimp [galoisCpxSeven]
    linear_combination -Complex.I_sq
  have hdet2 : galoisCpxSeven.secondMat.det = 7 := by
    rw [Matrix.det_fin_two]
    dsimp [galoisCpxSeven]
    linear_combination 2 * Complex.I_sq
  refine ⟨rfl, (yoshidaGaloisMat_preserves_sympFour galoisCpxSeven).mpr ⟨hdet1, hdet2⟩, ?_, ?_⟩
  · rw [trace_yoshidaGaloisMat]
    simp only [galoisCpxSeven, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · unfold yoshidaGaloisMat
    rw [det_blockDiagFour, hdet1, hdet2]
    norm_num

/-- Similitude preservation over `ZMod 5` and `ZMod 7` for `galoisModFive` and `galoisModSeven`. -/
theorem galoisModFive_and_seven_verified :
    galoisModFive.similitude = 3 ∧
      (yoshidaGaloisMat galoisModFive).transpose * sympFour (ZMod 5) *
          yoshidaGaloisMat galoisModFive = galoisModFive.similitude • sympFour (ZMod 5) ∧
      galoisModSeven.similitude = 4 ∧
      (yoshidaGaloisMat galoisModSeven).transpose * sympFour (ZMod 7) *
          yoshidaGaloisMat galoisModSeven = galoisModSeven.similitude • sympFour (ZMod 7) :=
  ⟨rfl, (yoshidaGaloisMat_preserves_sympFour galoisModFive).mpr ⟨by decide, by decide⟩,
   rfl, (yoshidaGaloisMat_preserves_sympFour galoisModSeven).mpr ⟨by decide, by decide⟩⟩

/-- Sharpness obstruction: no $\mu \in \mathbb{Q}$ makes `mismatchDetPair` preserve `sympFour ℚ`. -/
theorem no_similitude_mismatchDetPair :
    mismatchDetPair.firstMat.det = 6 ∧ mismatchDetPair.secondMat.det = 5 ∧
      mismatchDetPair.similitude = 6 ∧
      ∀ μ : ℚ, (yoshidaGaloisMat mismatchDetPair).transpose * sympFour ℚ *
          yoshidaGaloisMat mismatchDetPair ≠ μ • sympFour ℚ := by
  refine ⟨by norm_num [mismatchDetPair, Matrix.det_fin_two],
    by norm_num [mismatchDetPair, Matrix.det_fin_two], rfl, fun μ hSim ↦ ?_⟩
  let Gμ : GaloisBlockPair ℚ := ⟨mismatchDetPair.firstMat, mismatchDetPair.secondMat, μ⟩
  have hSim' : (yoshidaGaloisMat Gμ).transpose * sympFour ℚ * yoshidaGaloisMat Gμ =
      Gμ.similitude • sympFour ℚ := hSim
  obtain ⟨h1, h2⟩ := (yoshidaGaloisMat_preserves_sympFour Gμ).mp hSim'
  have hd1 : Gμ.firstMat.det = 6 := by norm_num [Gμ, mismatchDetPair, Matrix.det_fin_two]
  have hd2 : Gμ.secondMat.det = 5 := by norm_num [Gμ, mismatchDetPair, Matrix.det_fin_two]
  linarith

/-- Classical Siegel Yoshida weight pair $(k_1, k_2) = (4, 2)$ with Hodge--Tate $(0, 1, 2, 3)$. -/
def siegelFourTwo : SiegelWeightPair := ⟨4, 2⟩

/-- Classical Siegel Yoshida weight pair $(k_1, k_2) = (6, 2)$ with Hodge--Tate $(0, 2, 3, 5)$. -/
def siegelSixTwo : SiegelWeightPair := ⟨6, 2⟩

/-- Odd-difference elliptic weight pair $(k_1, k_2) = (5, 2)$ violating `Even (k₁ - k₂)`. -/
def oddDiffWeight : SiegelWeightPair := ⟨5, 2⟩

/-- Verification of `IsYoshidaWeight` and `![0, 1, 2, 3]` for `siegelFourTwo`. -/
theorem siegelFourTwo_hodge_verified :
    siegelFourTwo.highWeight = 4 ∧ siegelFourTwo.lowWeight = 2 ∧
      IsYoshidaWeight siegelFourTwo ∧ hodgeTateQuad siegelFourTwo = ![0, 1, 2, 3] :=
  ⟨rfl, rfl, ⟨by decide, by decide, ⟨1, by decide⟩⟩,
    funext (forall_fin_four rfl rfl rfl rfl)⟩

/-- Verification of `IsYoshidaWeight` and `![0, 2, 3, 5]` for `siegelSixTwo`. -/
theorem siegelSixTwo_hodge_verified :
    siegelSixTwo.highWeight = 6 ∧ siegelSixTwo.lowWeight = 2 ∧
      IsYoshidaWeight siegelSixTwo ∧ hodgeTateQuad siegelSixTwo = ![0, 2, 3, 5] :=
  ⟨rfl, rfl, ⟨by decide, by decide, ⟨2, by decide⟩⟩,
    funext (forall_fin_four rfl rfl rfl rfl)⟩

/-- Field evaluation and truncated quadruple `![0, 1, 2, 4]` for `oddDiffWeight`. -/
theorem oddDiffWeight_hodge_eval :
    oddDiffWeight.highWeight = 5 ∧ oddDiffWeight.lowWeight = 2 ∧
      hodgeTateQuad oddDiffWeight = ![0, 1, 2, 4] :=
  ⟨rfl, rfl, funext (forall_fin_four rfl rfl rfl rfl)⟩

/-- Sharpness obstruction: `oddDiffWeight` fails `IsYoshidaWeight` and Hodge--Tate self-duality. -/
theorem oddDiffWeight_parity_obstruction :
    ¬ IsYoshidaWeight oddDiffWeight ∧
      hodgeTateQuad oddDiffWeight 1 + hodgeTateQuad oddDiffWeight 2 ≠
        hodgeTateQuad oddDiffWeight 0 + hodgeTateQuad oddDiffWeight 3 :=
  ⟨fun ⟨_, _, hEven⟩ ↦ (by decide : ¬ Even 3) hEven, by decide⟩

end NumberTheory.Automorphic.RobertsYoshidaPkt
