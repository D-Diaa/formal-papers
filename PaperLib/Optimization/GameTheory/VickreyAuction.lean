/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.QuasilinearVCG
public import PaperLib.Optimization.GameTheory.SingleItemAuction

/-!
# Vickrey's Second-Price Auction and Clarke-Pivot VCG Reduction

This module develops Vickrey's (1961) classical single-item second-price sealed-bid auction over a
finite nonempty linearly ordered bidder set $\iota$ and proves its equivalence with the general
Vickrey–Clarke–Groves Clarke pivot mechanism (Clarke 1971; Groves 1973). All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Vickrey payment rule and ex-post individual rationality**: `MechanismDesign.vickreyPay` charges
  the winning bidder `MechanismDesign.highestBidder b` the highest rival bid
  `MechanismDesign.maxOtherBid b i` and charges losing bidders zero, satisfying payment
  nonnegativity against nonnegative rival bids (`MechanismDesign.vickreyPay_nonneg_of_nonneg`),
  exact indirect utility $\max(v_i - b^{(-i)}, 0)$
  (`MechanismDesign.singleItemUtility_vickrey_truthful_eq_max`), and nonnegative truthful utility
  (`MechanismDesign.singleItemUtility_vickrey_truthful_nonneg`).
- **Vickrey's theorem**: for $|\iota| \ge 2$, truthful bidding $b_i = v_i$ is weakly dominant on
  $\mathbb{R}$ and on $[0, \infty)$ (`MechanismDesign.isDominantBid_vickrey`,
  `MechanismDesign.isDominantBidOn_vickrey_Ici`), making `(highestBidder, vickreyPay)` single-item
  DSIC (`MechanismDesign.isSingleItemDSIC_vickrey`,
  `MechanismDesign.isSingleItemDSICOn_vickrey_Ici`).
- **VCG Clarke-pivot reduction**: `MechanismDesign.singleItemWelfareAlloc` maximizes utilitarian
  social welfare and its Clarke payment on `MechanismDesign.singleItemProfile b` coincides
  identically with `MechanismDesign.vickreyPay b i` against nonnegative rival bids
  (`MechanismDesign.clarkePayment_singleItemProfile_eq_vickreyPay`,
  `MechanismDesign.quasilinearUtility_clarkePayment_singleItemProfile`).

## Main definitions

- `MechanismDesign.vickreyPay`: Vickrey second-price payment rule.
- `MechanismDesign.singleItemWelfareAlloc`: utilitarian welfare-maximizing single-item allocation
  rule induced by deterministic `MechanismDesign.highestBidder` tie-breaking.

## Main results

- `MechanismDesign.vickreyPay_nonneg_of_nonneg`: payment nonnegativity against nonnegative rival
  bids.
- `MechanismDesign.singleItemUtility_vickrey_le_max`,
  `MechanismDesign.singleItemUtility_vickrey_truthful_eq_max`,
  `MechanismDesign.singleItemUtility_vickrey_truthful_nonneg`,
  `MechanismDesign.singleItemUtility_vickrey_truthful_le_of_nonneg`: indirect utility bounds and
  ex-post individual rationality under `vickreyPay`.
- `MechanismDesign.isDominantBid_vickrey`, `MechanismDesign.isDominantBidOn_vickrey_Ici`,
  `MechanismDesign.isSingleItemDSIC_vickrey`, `MechanismDesign.isSingleItemDSICOn_vickrey_Ici`:
  Vickrey's dominant-strategy truthfulness theorem on $\mathbb{R}$ and on $[0, \infty)$.
- `MechanismDesign.maximizesWelfare_singleItemWelfareAlloc`,
  `MechanismDesign.singleItemWelfareAlloc_singleItemProfile`,
  `MechanismDesign.clarkePayment_singleItemProfile_eq_vickreyPay`,
  `MechanismDesign.quasilinearUtility_clarkePayment_singleItemProfile`: Clarke-pivot VCG reduction
  to the Vickrey second-price auction.

## References

* W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, *J. Finance*
  **16** (1961), no. 1, 8--37.
* E. H. Clarke, *Multipart pricing of public goods*, *Public Choice* **11** (1971), 17--33.
* T. Groves, *Incentives in teams*, *Econometrica* **41** (1973), no. 4, 617--631.

## Tags

mechanism design, Vickrey auction, second-price auction, VCG mechanism, Clarke pivot, DSIC
-/

public section

namespace MechanismDesign

section VickreyAndClarke

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- The classical *Vickrey second-price payment rule*: the winning bidder `highestBidder b` pays
`maxOtherBid b i` and every losing bidder pays $0$. -/
noncomputable def vickreyPay (b : ι → ℝ) (i : ι) : ℝ :=
  if highestBidder b = i then maxOtherBid b i else 0

/-- Definitional unfolding of `vickreyPay`. -/
theorem vickreyPay_def (b : ι → ℝ) (i : ι) :
    vickreyPay b i = if highestBidder b = i then maxOtherBid b i else 0 := by rfl

/-- Pointwise evaluation formula for `vickreyPay`. -/
@[grind =]
theorem vickreyPay_apply (b : ι → ℝ) (i : ι) :
    vickreyPay b i = if highestBidder b = i then maxOtherBid b i else 0 := by rfl

/-- Winning bidder's payment under `vickreyPay`. -/
theorem vickreyPay_of_eq {b : ι → ℝ} {i : ι} (h : highestBidder b = i) :
    vickreyPay b i = maxOtherBid b i := by simp only [vickreyPay_apply, h, ↓reduceIte]

/-- Losing bidder's payment under `vickreyPay`. -/
theorem vickreyPay_of_ne {b : ι → ℝ} {i : ι} (h : highestBidder b ≠ i) :
    vickreyPay b i = 0 := by simp only [vickreyPay_apply, h, ↓reduceIte]

/-- When $|\iota| \ge 2$ and all rival bids $b_j$ ($j \ne i$) are nonnegative, `vickreyPay b i` is
nonnegative. -/
theorem vickreyPay_nonneg_of_nonneg (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hb : ∀ j ≠ i, 0 ≤ b j) : 0 ≤ vickreyPay b i := by
  by_cases hwin : highestBidder b = i
  · rw [vickreyPay_of_eq hwin]
    obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard b i
    exact heq ▸ hb j hj
  · rw [vickreyPay_of_ne hwin]

/-! ### Indirect utility, individual rationality, and Vickrey's theorem -/

/-- Universal upper bound on single-item utility under `vickreyPay`: at any bid profile $b$, bidder
$i$'s utility is at most $\max(v_i - b^{(-i)}, 0)$. -/
theorem singleItemUtility_vickrey_le_max (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleItemUtility highestBidder vickreyPay v_i b i ≤ max (v_i - maxOtherBid b i) 0 := by
  by_cases hwin : highestBidder b = i
  · rw [singleItemUtility_of_eq hwin, vickreyPay_of_eq hwin]
    exact le_max_left _ _
  · rw [singleItemUtility_of_ne hwin, vickreyPay_of_ne hwin, neg_zero]
    exact le_max_right _ _

/-- **Exact indirect utility of truthful bidding under `vickreyPay`**: when $|\iota| \ge 2$,
truthful bidding $(v_i, b_{-i})$ achieves exact utility $\max(v_i - b^{(-i)}, 0)$ regardless of
tie-breaking. -/
theorem singleItemUtility_vickrey_truthful_eq_max (hcard : 1 < Fintype.card ι) (v_i : ℝ)
    (b : ι → ℝ) (i : ι) :
    singleItemUtility highestBidder vickreyPay v_i (Function.update b i v_i) i =
      max (v_i - maxOtherBid b i) 0 := by
  by_cases hwin : highestBidder (Function.update b i v_i) = i
  · have hle : maxOtherBid b i ≤ v_i := by
      simpa only [maxOtherBid_update_self, Function.update_self] using
        maxOtherBid_le_of_highestBidder hcard hwin
    rw [singleItemUtility_of_eq hwin, vickreyPay_of_eq hwin, maxOtherBid_update_self,
      max_eq_left (sub_nonneg.mpr hle)]
  · have hle : v_i ≤ maxOtherBid b i := by
      simpa only [maxOtherBid_update_self, Function.update_self] using
        le_maxOtherBid_of_highestBidder_ne hcard hwin
    rw [singleItemUtility_of_ne hwin, vickreyPay_of_ne hwin, neg_zero,
      max_eq_right (sub_nonpos.mpr hle)]

/-- **Unconditional nonnegativity of truthful Vickrey utility**: when $|\iota| \ge 2$, truthful
bidding guarantees nonnegative utility against *any* rival bid profile $b$. -/
theorem singleItemUtility_vickrey_truthful_nonneg (hcard : 1 < Fintype.card ι) (v_i : ℝ)
    (b : ι → ℝ) (i : ι) :
    0 ≤ singleItemUtility highestBidder vickreyPay v_i (Function.update b i v_i) i := by
  rw [singleItemUtility_vickrey_truthful_eq_max hcard]
  exact le_max_right _ _

/-- Against nonnegative rival bids, truthful winning utility under `vickreyPay` is bounded above by
the bidder's valuation $v_i$. -/
theorem singleItemUtility_vickrey_truthful_le_of_nonneg {v_i : ℝ} {b : ι → ℝ} {i : ι}
    (hb : 0 ≤ maxOtherBid b i) (hwin : highestBidder (Function.update b i v_i) = i) :
    singleItemUtility highestBidder vickreyPay v_i (Function.update b i v_i) i ≤ v_i := by
  rw [singleItemUtility_of_eq hwin, vickreyPay_of_eq hwin, maxOtherBid_update_self]
  exact sub_le_self v_i hb

/-- **Weak dominance of truthful bidding in Vickrey's auction on $\mathbb{R}$**: for $|\iota| \ge 2$
and every valuation $v_i \in \mathbb{R}$, truthful bidding $v_i$ is weakly dominant on $\mathbb{R}$
in `(highestBidder, vickreyPay)`. -/
theorem isDominantBid_vickrey (hcard : 1 < Fintype.card ι) (i : ι) (v_i : ℝ) :
    IsDominantBid (ι := ι) highestBidder vickreyPay i v_i v_i := by
  rw [isDominantBid_iff]
  intro b b'_i
  rw [singleItemUtility_vickrey_truthful_eq_max hcard]
  simpa only [maxOtherBid_update_self] using
    singleItemUtility_vickrey_le_max v_i (Function.update b i b'_i) i

/-- **Weak dominance of truthful bidding in Vickrey's auction on $[0, \infty)$**: for
$|\iota| \ge 2$ and $v_i \ge 0$, truthful bidding $v_i \in [0, \infty)$ is weakly dominant on
$[0, \infty)$ in `(highestBidder, vickreyPay)`. -/
theorem isDominantBidOn_vickrey_Ici (hcard : 1 < Fintype.card ι) (i : ι) {v_i : ℝ}
    (hv : 0 ≤ v_i) :
    IsDominantBidOn (ι := ι) highestBidder vickreyPay (Set.Ici 0) i v_i v_i :=
  (isDominantBid_vickrey hcard i v_i).isDominantBidOn (Set.mem_Ici.mpr hv)

/-- **Vickrey's Theorem (unrestricted bids and valuations)**: for $|\iota| \ge 2$, the Vickrey
second-price auction `(highestBidder, vickreyPay)` is single-item DSIC on $\mathbb{R}$. -/
theorem isSingleItemDSIC_vickrey (hcard : 1 < Fintype.card ι) :
    IsSingleItemDSIC (ι := ι) highestBidder vickreyPay := by
  rw [isSingleItemDSIC_def]
  exact isDominantBid_vickrey hcard

/-- **Vickrey's Theorem on $[0, \infty)$**: for $|\iota| \ge 2$, the Vickrey second-price auction
`(highestBidder, vickreyPay)` is single-item DSIC on $[0, \infty)$. -/
theorem isSingleItemDSICOn_vickrey_Ici (hcard : 1 < Fintype.card ι) :
    IsSingleItemDSICOn (ι := ι) highestBidder vickreyPay (Set.Ici 0) :=
  (isSingleItemDSIC_vickrey hcard).isSingleItemDSICOn (Set.Ici 0)

/-! ### VCG Clarke-pivot bridge to the Vickrey second-price auction -/

/-- Utilitarian welfare-maximizing allocation rule on $\iota \to \iota \to \mathbb{R}$ induced by
deterministic `highestBidder` tie-breaking over outcome welfare sums $\sum_{j \in \iota} B_j(a)$. -/
noncomputable def singleItemWelfareAlloc (B : ι → ι → ℝ) : ι :=
  highestBidder (fun a ↦ ∑ j : ι, B j a)

/-- Definitional unfolding of `singleItemWelfareAlloc`. -/
theorem singleItemWelfareAlloc_def (B : ι → ι → ℝ) :
    singleItemWelfareAlloc B = highestBidder (fun a ↦ ∑ j : ι, B j a) := by rfl

/-- `singleItemWelfareAlloc` maximizes utilitarian social welfare across all profiles
$B : \iota \to \iota \to \mathbb{R}$. -/
theorem maximizesWelfare_singleItemWelfareAlloc :
    MaximizesWelfare (ι := ι) (α := ι) singleItemWelfareAlloc := by
  rw [maximizesWelfare_iff]
  intro B a
  exact le_bid_highestBidder (fun a' ↦ ∑ j : ι, B j a') a

/-- On embedded single-item bid profiles, `singleItemWelfareAlloc` coincides with
`highestBidder`. -/
@[simp, grind =]
theorem singleItemWelfareAlloc_singleItemProfile (b : ι → ℝ) :
    singleItemWelfareAlloc (singleItemProfile b) = highestBidder b := by
  have hsum : (fun a ↦ ∑ j : ι, singleItemProfile b j a) = b := by
    ext a
    rw [Finset.sum_eq_single a
      (fun j _ hja ↦ by simp only [singleItemProfile_apply, hja.symm, ↓reduceIte])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp only [singleItemProfile_apply, ↓reduceIte]
  simp only [singleItemWelfareAlloc, hsum]

/-- **VCG Clarke-pivot reduction to Vickrey payments**: when $|\iota| \ge 2$ and all rival bids
$b_j$ ($j \ne i$) are nonnegative, the general Clarke payment
`clarkePayment singleItemWelfareAlloc` evaluated at `singleItemProfile b` equals
`vickreyPay b i`. -/
theorem clarkePayment_singleItemProfile_eq_vickreyPay (hcard : 1 < Fintype.card ι)
    {b : ι → ℝ} {i : ι} (hb : ∀ j ≠ i, 0 ≤ b j) :
    clarkePayment singleItemWelfareAlloc (singleItemProfile b) i = vickreyPay b i := by
  have herase_eval : ∀ a : ι,
      ∑ j ∈ Finset.univ.erase i, singleItemProfile b j a = if a = i then 0 else b a := by
    intro a
    rcases eq_or_ne a i with rfl | hne
    · simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [singleItemProfile_apply, (Finset.mem_erase.mp hj).1.symm, ↓reduceIte]
    · simp only [hne, ↓reduceIte]
      rw [Finset.sum_eq_single a
        (fun j _ hja ↦ by simp only [singleItemProfile_apply, hja.symm, ↓reduceIte])
        (fun ha ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩) ha)]
      simp only [singleItemProfile_apply, ↓reduceIte]
  have hmax_nonneg : 0 ≤ maxOtherBid b i := by
    obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard b i
    exact heq ▸ hb j hj
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ ∑ j ∈ Finset.univ.erase i, singleItemProfile b j a) = maxOtherBid b i := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [herase_eval a]
      rcases eq_or_ne a i with rfl | hne
      · simpa only [↓reduceIte] using hmax_nonneg
      · simpa only [hne, ↓reduceIte] using le_maxOtherBid hcard b hne
    · obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard b i
      rw [← heq]
      have hle := Finset.le_sup' (fun a ↦ ∑ k ∈ Finset.univ.erase i, singleItemProfile b k a)
        (Finset.mem_univ j)
      rw [herase_eval j] at hle
      simpa only [hj, ↓reduceIte] using hle
  rw [clarkePayment_apply, hsup, singleItemWelfareAlloc_singleItemProfile,
    herase_eval (highestBidder b), vickreyPay_apply]
  by_cases hwin : highestBidder b = i
  · simp only [hwin, ↓reduceIte, sub_zero]
  · simp only [hwin, ↓reduceIte]
    rw [bid_highestBidder_eq_maxBid b, ← maxOtherBid_eq_maxBid_of_highestBidder_ne hcard hwin,
      sub_self]

/-- On embedded single-item profiles with nonnegative rival bids, VCG Clarke-pivot quasilinear
utility coincides identically with Vickrey single-item utility. -/
theorem quasilinearUtility_clarkePayment_singleItemProfile (hcard : 1 < Fintype.card ι)
    (v_i : ℝ) {b : ι → ℝ} {i : ι} (hb : ∀ j ≠ i, 0 ≤ b j) :
    quasilinearUtility singleItemWelfareAlloc (clarkePayment singleItemWelfareAlloc)
      (singleItemVal v_i i) (singleItemProfile b) i =
      singleItemUtility highestBidder vickreyPay v_i b i := by
  rw [quasilinearUtility_apply, singleItemWelfareAlloc_singleItemProfile,
    clarkePayment_singleItemProfile_eq_vickreyPay hcard hb, singleItemVal_apply,
    singleItemUtility_apply]

-- Non-vacuity witness on two bidders `Fin 2`.
example : IsSingleItemDSIC (ι := Fin 2) highestBidder vickreyPay :=
  isSingleItemDSIC_vickrey (by decide)

example (b : Fin 2 → ℝ) (hb : ∀ j : Fin 2, 0 ≤ b j) (i : Fin 2) :
    clarkePayment singleItemWelfareAlloc (singleItemProfile b) i = vickreyPay b i :=
  clarkePayment_singleItemProfile_eq_vickreyPay (by decide) fun j _ ↦ hb j

end VickreyAndClarke

end MechanismDesign
