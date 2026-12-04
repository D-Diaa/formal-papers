module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanTheorems
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRankTheorems

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Real-Symmetric Blaschke Factorization, Holomorphic Square Roots, and Simple-Zero Divisibility

This module develops the real-symmetric Blaschke and holomorphic square-root toolkit on
$H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`) and its real-symmetric Banach
$\mathbb{R}$-subalgebra $H^\infty_{\mathbb{R}}(B(0, 1))$ (`Complex.HInftyRealSubalg`):

1. **Holomorphic square roots** (`Complex.exists_sq_eq_of_forall_ne_zero`,
   `Complex.exists_real_sq_eq_of_pos_on_Ioo`,
   `Complex.exists_real_sq_eq_or_neg_of_forall_ne_zero`): extraction of bounded holomorphic square
   roots of zero-free elements on the simply connected unit disc $B(0, 1)$ via
   `TauCeti.exists_differentiableOn_eqOn_exp_comp`, with sign-normalized Schwarz-symmetric roots
   in $H^\infty_{\mathbb{R}}(B(0, 1))$.
2. **Schwarz-symmetry of Blaschke products and real-symmetric factorization**
   (`Complex.schwarzSymmHInfty_blaschkeSeqHInfty`,
   `Complex.isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero`,
   `Complex.isSchwarzSymmetric_blaschkeSeqHInfty_neg_one_of_im_eq_zero`,
   `Complex.exists_real_blaschke_decomp`, `Complex.exists_real_cnbp_decomp`,
   `Complex.isCarlesonNewmanBlaschke_frostmanShift_real_mem_HInftyRealSubalg`,
   `Complex.exists_real_approx_cnbp_mul_symmSq`): conjugation action on infinite Blaschke products,
   canonical decomposition $f = (c \cdot C \cdot C^*) \cdot G$ into a real-zero Blaschke product, a
   conjugate pair of upper/lower-half-plane Blaschke products, and a nowhere-vanishing
   real-symmetric factor, the corresponding CNBP factorization $B = p \cdot b \cdot b^*$, real
   Frostman shifts, and norm approximation by $p \cdot (H \cdot H^*)$ with $p$ a real-zero CNBP
   and $H$ free of real zeros.
3. **Simple-zero Blaschke divisibility and real-zero partition**
   (`Complex.exists_mul_eq_of_simple_blaschke_zero_subset`,
   `Complex.exists_real_simple_blaschke_partition`): division in $H^\infty_b(B(0, 1))$ and
   $H^\infty_{\mathbb{R}}(B(0, 1))$ by a simple-zero Blaschke product and splitting of a simple
   real-zero Blaschke product according to an arbitrary predicate on $\mathbb{R}$.

## Main declarations

- `Complex.exists_sq_eq_of_forall_ne_zero`, `Complex.exists_real_sq_eq_of_pos_on_Ioo`,
  `Complex.exists_real_sq_eq_or_neg_of_forall_ne_zero`
- `Complex.schwarzSymmHInfty_blaschkeSeqHInfty`,
  `Complex.isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero`,
  `Complex.isSchwarzSymmetric_blaschkeSeqHInfty_neg_one_of_im_eq_zero`,
  `Complex.exists_real_blaschke_decomp`, `Complex.exists_real_cnbp_decomp`,
  `Complex.isCarlesonNewmanBlaschke_frostmanShift_real_mem_HInftyRealSubalg`,
  `Complex.exists_real_approx_cnbp_mul_symmSq`
- `Complex.exists_mul_eq_of_simple_blaschke_zero_subset`,
  `Complex.exists_real_simple_blaschke_partition`
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

/-! ### 1. Holomorphic Square Roots in $H^\infty_b(B(0, 1))$ and $H^\infty_{\mathbb{R}}(B(0, 1))$ -/

section HolomorphicSquareRoots

/-- Every nowhere-vanishing element $F \in H^\infty_b(B(0, 1))$ admits a holomorphic square root
$G \in H^\infty_b(B(0, 1))$ with $G^2 = F$. -/
theorem exists_sq_eq_of_forall_ne_zero (F : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hF : ∀ z : ball (0 : ℂ) 1, F.1 z ≠ 0) :
    ∃ G : HInftyBanachAlg (ball (0 : ℂ) 1), G ^ 2 = F := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  have h0 : (0 : ℂ) ∉ bcfZeroExtend F.1 '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hz0⟩
    rw [bcfZeroExtend_of_mem F.1 hz] at hz0
    exact hF ⟨z, hz⟩ hz0
  obtain ⟨L, hL_diff, hL_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball F.2 h0
  let g : ℂ → ℂ := fun z ↦ Complex.exp (L z / 2)
  have hg_sq : ∀ z ∈ ball (0 : ℂ) 1, g z ^ 2 = bcfZeroExtend F.1 z := fun z hz ↦ by
    dsimp only [g]
    rw [sq, ← Complex.exp_add, add_halves]
    exact hL_eq hz
  have hg_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g := by
    refine ⟨fun z hz ↦ ((hL_diff z hz).div_const 2).cexp, Real.sqrt ‖F‖, Real.sqrt_nonneg _,
      fun z hz ↦ ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    rw [← norm_pow, hg_sq z hz]
    exact norm_bcfZeroExtend_le_norm F z
  refine ⟨toHInftyBanachAlg hg_hol, Subtype.ext ?_⟩
  ext z
  change (g z.1) ^ 2 = F.1 z
  rw [hg_sq z.1 z.2, bcfZeroExtend_of_mem F.1 z.2]

private lemma real_Ioo_constant_sign_of_ne_zero {F : HInftyRealSubalg}
    (hF : ∀ z : ball (0 : ℂ) 1, F.1.1 z ≠ 0) :
    (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        0 < (F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∨
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re < 0) := by
  let φ : ℝ → ℝ := fun x ↦ (bcfZeroExtend F.1.1 (x : ℂ)).re
  have hφ_cont : ContinuousOn φ (Ioo (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (F.1.2.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hx ↦
        ofReal_mem_ball_of_mem_Ioo hx)
  have hφ_ne : ∀ x ∈ Ioo (-1 : ℝ) 1, φ x ≠ 0 := fun x hx h0 ↦ by
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    have hre : (F.1.1 ⟨(x : ℂ), hxu⟩).re = 0 := by simpa [φ, bcfZeroExtend_of_mem _ hxu] using h0
    have him : (F.1.1 ⟨(x : ℂ), hxu⟩).im = 0 :=
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp F.2 x hx
    exact hF ⟨(x : ℂ), hxu⟩ (Complex.ext hre him)
  have hpre : IsPreconnected (φ '' Ioo (-1 : ℝ) 1) := isPreconnected_Ioo.image φ hφ_cont
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne (hφ_ne 0 h0_mem) with hneg | hpos
  · right; intro x hx
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    rcases lt_or_gt_of_ne (hφ_ne x hx) with hxneg | hxpos
    · simpa [φ, bcfZeroExtend_of_mem _ hxu] using hxneg
    · exfalso
      obtain ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨0, h0_mem, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hxpos.le⟩
      exact hφ_ne y hy hy0
  · left; intro x hx
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    rcases lt_or_gt_of_ne (hφ_ne x hx) with hxneg | hxpos
    · exfalso
      obtain ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hxneg.le, hpos.le⟩
      exact hφ_ne y hy hy0
    · simpa [φ, bcfZeroExtend_of_mem _ hxu] using hxpos

/-- Every nowhere-vanishing $F \in H^\infty_{\mathbb{R}}(B(0, 1))$ that is strictly positive on
$(-1, 1)$ admits a Schwarz-symmetric square root $G \in H^\infty_{\mathbb{R}}(B(0, 1))$ with
$G^2 = F$, $\mathrm{Re}\, G(x) > 0$ for all $x \in (-1, 1)$, and `IsUnit F → IsUnit G`. -/
theorem exists_real_sq_eq_of_pos_on_Ioo (F : HInftyRealSubalg)
    (hF : ∀ z : ball (0 : ℂ) 1, F.1.1 z ≠ 0)
    (hpos : ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
      0 < (F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) :
    ∃ G : HInftyRealSubalg,
      G ^ 2 = F ∧
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        0 < (G.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) ∧
      (IsUnit F → IsUnit G) := by
  obtain ⟨G₀, hG₀_sq⟩ := exists_sq_eq_of_forall_ne_zero F.1 hF
  have hG₀_symm : IsSchwarzSymmetric G₀ := by
    rw [isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero]
    intro x hx
    have hxu := ofReal_mem_ball_of_mem_Ioo hx
    have hsq : (G₀.1 ⟨(x : ℂ), hxu⟩) ^ 2 = F.1.1 ⟨(x : ℂ), hxu⟩ := by
      simpa [sq] using congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 ⟨(x : ℂ), hxu⟩)
        hG₀_sq
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    rw [sq, Complex.mul_re] at hre
    rw [sq, Complex.mul_im, isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp F.2 x hx] at him
    have hFpos := hpos x hx
    by_contra him_ne
    have hre0 : (G₀.1 ⟨(x : ℂ), hxu⟩).re = 0 :=
      (mul_eq_zero.mp (by
        linarith : (G₀.1 ⟨(x : ℂ), hxu⟩).re * (G₀.1 ⟨(x : ℂ), hxu⟩).im = 0)).resolve_right him_ne
    nlinarith [sq_nonneg (G₀.1 ⟨(x : ℂ), hxu⟩).im]
  let G₁ : HInftyRealSubalg := ⟨G₀, hG₀_symm⟩
  have hG₁_sq : G₁ ^ 2 = F := Subtype.ext hG₀_sq
  have hG₁_ne : ∀ z : ball (0 : ℂ) 1, G₁.1.1 z ≠ 0 := fun z hz ↦ by
    have hsq := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 z) hG₀_sq
    exact hF z (by simpa [sq, G₁, hz] using hsq.symm)
  rcases real_Ioo_constant_sign_of_ne_zero hG₁_ne with hG₁_pos | hG₁_neg
  · exact ⟨G₁, hG₁_sq, hG₁_pos, fun hu ↦ isUnit_of_mul_isUnit_left (by rwa [← sq, hG₁_sq])⟩
  · refine ⟨-G₁, by rw [neg_sq, hG₁_sq], fun x hx ↦ ?_,
      fun hu ↦ isUnit_of_mul_isUnit_left (by rwa [← sq, neg_sq, hG₁_sq])⟩
    have hneg : ((-G₁).1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re =
        -(G₁.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re := rfl
    rw [hneg]; linarith [hG₁_neg x hx]

/-- Every nowhere-vanishing element $F \in H^\infty_{\mathbb{R}}(B(0, 1))$ satisfies either
$F = G^2$ or $-F = G^2$ for some $G \in H^\infty_{\mathbb{R}}(B(0, 1))$. -/
theorem exists_real_sq_eq_or_neg_of_forall_ne_zero (F : HInftyRealSubalg)
    (hF : ∀ z : ball (0 : ℂ) 1, F.1.1 z ≠ 0) :
    (∃ G : HInftyRealSubalg, G ^ 2 = F) ∨ (∃ G : HInftyRealSubalg, G ^ 2 = -F) := by
  rcases real_Ioo_constant_sign_of_ne_zero hF with hpos | hneg
  · obtain ⟨G, hG_sq, _, _⟩ := exists_real_sq_eq_of_pos_on_Ioo F hF hpos
    exact Or.inl ⟨G, hG_sq⟩
  · have hneg_ne : ∀ z : ball (0 : ℂ) 1, (-F).1.1 z ≠ 0 := fun z hz ↦ hF z (neg_eq_zero.mp hz)
    have hneg_pos : ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        0 < ((-F).1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re := fun x hx ↦ by
      have h : ((-F).1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re =
          -(F.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re := rfl
      rw [h]; linarith [hneg x hx]
    obtain ⟨G, hG_sq, _, _⟩ := exists_real_sq_eq_of_pos_on_Ioo (-F) hneg_ne hneg_pos
    exact Or.inr ⟨G, hG_sq⟩

end HolomorphicSquareRoots

/-! ### 2. Schwarz-Symmetry of Blaschke Products and Real-Symmetric Factorization -/

section RealBlaschkeFactorization

/-- Complex conjugation preserves Blaschke sequences in $B(0, 1)$. -/
theorem isBlaschkeSeq_conj {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    IsBlaschkeSeq (fun k ↦ conj (z k)) :=
  ⟨fun k ↦ conj_mem_ball_zero_one (hz.1 k), by simpa only [norm_conj] using hz.2⟩

private lemma conj_normalizedBlaschkeFactor_conj (a w : ℂ) :
    conj (normalizedBlaschkeFactor a (conj w)) = normalizedBlaschkeFactor (conj a) w := by
  by_cases ha0 : a = 0
  · simp [normalizedBlaschkeFactor_def, ha0]
  · have hca0 : conj a ≠ 0 := star_ne_zero.mpr ha0
    simp only [normalizedBlaschkeFactor_def, ha0, hca0, ↓reduceIte, map_mul, map_div₀, map_sub,
      map_one, Complex.conj_conj, Complex.conj_ofReal, norm_conj]

/-- Action of Schwarz conjugate-reflection on a bundled Blaschke product:
$(B_{u, z})^* = B_{u^{-1}, \bar{z}}$. -/
theorem schwarzSymmHInfty_blaschkeSeqHInfty {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) :
    schwarzSymmHInfty (blaschkeSeqHInfty u hz) =
      blaschkeSeqHInfty u⁻¹ (isBlaschkeSeq_conj hz) := by
  apply Subtype.ext; ext w
  rw [coe_schwarzSymmHInfty_apply, coe_blaschkeSeqHInfty_apply, coe_blaschkeSeqHInfty_apply,
    blaschkeSeqMap_def, blaschkeSeqMap_def, map_mul, (Circle.coe_inv_eq_conj u).symm]
  congr 1
  have hm := multipliable_normalizedBlaschkeFactor hz (conj_mem_ball_zero_one w.2)
  have hprod : HasProd (fun k : ι ↦ conj (normalizedBlaschkeFactor (z k) (conj w.1)))
      (conj (∏' k : ι, normalizedBlaschkeFactor (z k) (conj w.1))) :=
    show Tendsto _ _ _ by
      simpa only [Function.comp_def, map_prod] using
        Complex.continuous_conj.continuousAt.tendsto.comp hm.hasProd
  simpa only [conj_normalizedBlaschkeFactor_conj] using hprod.tprod_eq.symm

/-- A normalized Blaschke product with phase $1$ and purely real zeros is Schwarz-symmetric. -/
theorem isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (hreal : ∀ i : ι, (z i).im = 0) :
    IsSchwarzSymmetric (blaschkeSeqHInfty 1 hz) := by
  rw [isSchwarzSymmetric_iff, schwarzSymmHInfty_blaschkeSeqHInfty]
  apply Subtype.ext; ext w
  simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, inv_one]
  congr 2; funext k; rw [Complex.conj_eq_iff_im.mpr (hreal k)]

/-- A normalized Blaschke product with phase $-1$ and purely real zeros is Schwarz-symmetric. -/
theorem isSchwarzSymmetric_blaschkeSeqHInfty_neg_one_of_im_eq_zero {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (hreal : ∀ i : ι, (z i).im = 0) :
    IsSchwarzSymmetric (blaschkeSeqHInfty (-1) hz) := by
  rw [isSchwarzSymmetric_iff, schwarzSymmHInfty_blaschkeSeqHInfty]
  apply Subtype.ext; ext w
  simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, inv_neg, inv_one]
  congr 2; funext k; rw [Complex.conj_eq_iff_im.mpr (hreal k)]

private lemma hInfty_mul_eq_zero_iff {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f * g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun hfg ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra h; push Not at h; rcases h with ⟨hf, hg⟩
  have hfn : ∃ z₀ : ball (0 : ℂ) 1, f.1 z₀ ≠ 0 := by
    by_contra! hall; exact hf (Subtype.ext (by ext z; exact hall z))
  obtain ⟨z₀, hz₀⟩ := hfn
  have hev : ∀ᶠ w in 𝓝 z₀.1, bcfZeroExtend f.1 w ≠ 0 :=
    (f.2.continuousOn.continuousAt (isOpen_ball.mem_nhds z₀.2)).eventually_ne
      (by rwa [bcfZeroExtend_of_mem f.1 z₀.2])
  have hg_ev : ∀ᶠ w in 𝓝 z₀.1, bcfZeroExtend g.1 w = 0 := by
    filter_upwards [hev, isOpen_ball.mem_nhds z₀.2] with w hfw hw
    have hm := congrArg (fun h : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ h.1 ⟨w, hw⟩) hfg
    change f.1 ⟨w, hw⟩ * g.1 ⟨w, hw⟩ = 0 at hm
    rw [bcfZeroExtend_of_mem f.1 hw] at hfw
    rw [bcfZeroExtend_of_mem g.1 hw]
    exact (mul_eq_zero.mp hm).resolve_left hfw
  have hg_eq := (g.2.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected z₀.2 hg_ev
  exact hg (Subtype.ext (by ext z; simpa [bcfZeroExtend_of_mem g.1 z.2] using hg_eq z.2))

private lemma hInfty_mul_left_cancel {a b c : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  sub_eq_zero.mp ((hInfty_mul_eq_zero_iff.mp (by rw [mul_sub, h, sub_self])).resolve_left ha)

private lemma exists_countable_blaschkeSeqHInfty_of_isBlaschkeElement
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) :
    ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ) (hz : IsBlaschkeSeq z),
      B = blaschkeSeqHInfty u hz := by
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · obtain ⟨L, rfl⟩ := Quotient.exists_rep A
    let z : Fin L.length → ℂ := fun i ↦ L.get i
    have hz : IsBlaschkeSeq z := isBlaschkeSeq_of_finite fun i ↦
      mem_ball_zero_iff.mpr (hA (L.get i) (List.get_mem L i))
    obtain ⟨u', hA', heq⟩ := blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz
    have hmap : Finset.univ.val.map z = (L : Multiset ℂ) := by
      have h1 : (List.ofFn z : Multiset ℂ) = (L : Multiset ℂ) := by rw [List.ofFn_get]
      rw [← h1, List.ofFn_eq_map, ← Multiset.map_coe]
      rfl
    let v : Circle := u * u'⁻¹
    refine ⟨Fin L.length, inferInstance, v, z, hz, Subtype.ext ?_⟩
    ext w
    have h1 := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 w) heq
    simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul,
      coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, hmap] at h1 ⊢
    rw [h1]
    have hcoe : (v : ℂ) * (u' : ℂ) = (u : ℂ) := by
      dsimp only [v]
      rw [Circle.coe_mul, mul_assoc, Circle.coe_inv_eq_conj, mul_comm (conj (u' : ℂ)),
        Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]
    calc (u : ℂ) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) ↑L).prod
        = ((v : ℂ) * (u' : ℂ)) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) ↑L).prod := by
          rw [hcoe]
      _ = (v : ℂ) * ((u' : ℂ) * (Multiset.map (fun a ↦ blaschkeFactor a w.1) ↑L).prod) := by ring
  · exact ⟨ℕ, inferInstance, u, z, hz, rfl⟩

private lemma analyticAt_normalizedBlaschkeFactor {a p : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hp : p ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (normalizedBlaschkeFactor a) p := by
  by_cases ha0 : a = 0
  · rw [show normalizedBlaschkeFactor a = id from funext fun ζ ↦ by
      simp [normalizedBlaschkeFactor_def, ha0]]
    exact analyticAt_id
  · rw [show normalizedBlaschkeFactor a = fun ζ ↦
        (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - ζ) / (1 - starRingEnd ℂ a * ζ)) from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hp ha))

private lemma analyticOrderAt_normalizedBlaschkeFactor_eq {a p : ℂ}
    (ha : ‖a‖ < 1) (hp : p ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (normalizedBlaschkeFactor a) p = if p = a then 1 else 0 := by
  have hden_ne : 1 - starRingEnd ℂ a * p ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.mp hp).le ha
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - a) p := analyticAt_id.sub analyticAt_const
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹) p :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden_ne
  by_cases ha0 : a = 0
  · subst ha0
    rw [show normalizedBlaschkeFactor 0 = fun z : ℂ ↦ z - 0 from by
      ext z; simp [normalizedBlaschkeFactor_zero]]
    split_ifs with h
    · subst h; exact analyticOrderAt_id_sub_const_self
    · exact hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h)
  · have hc_ne : -(starRingEnd ℂ a / (‖a‖ : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (star_ne_zero.mpr ha0)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)))
    have hfn : normalizedBlaschkeFactor a =
        (fun _ : ℂ ↦ -(starRingEnd ℂ a / (‖a‖ : ℂ))) *
          ((fun z : ℂ ↦ z - a) * (fun z : ℂ ↦ (1 - starRingEnd ℂ a * z)⁻¹)) := by
      ext z; simp only [normalizedBlaschkeFactor_def, ha0, ↓reduceIte, Pi.mul_apply]; ring
    rw [hfn, analyticOrderAt_mul analyticAt_const (hlin_an.mul hinv_an),
      analyticAt_const.analyticOrderAt_eq_zero.mpr hc_ne, zero_add,
      analyticOrderAt_mul hlin_an hinv_an,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden_ne), add_zero]
    split_ifs with h
    · subst h; exact analyticOrderAt_id_sub_const_self
    · exact hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h)

private lemma finite_fiber_blaschkeSeq {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ({k : ι | z k = w}).Finite := by
  have hev := hz.2.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (sub_pos.mpr (mem_ball_zero_iff.mp hw)))
  rw [Filter.eventually_cofinite] at hev
  exact hev.subset fun k hk ↦ by
    change ¬ (1 - ‖z k‖ < 1 - ‖w‖)
    rw [Set.mem_ofPred_eq] at hk; rw [hk]; exact lt_irrefl _

private lemma analyticOrderAt_blaschkeSeqHInfty {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (w : ball (0 : ℂ) 1) :
    analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty u hz).1) w.1 =
      ((finite_fiber_blaschkeSeq hz w.1 w.2).toFinset.card : ℕ∞) := by
  classical
  let F : Finset ι := (finite_fiber_blaschkeSeq hz w.1 w.2).toFinset
  have hsplit := blaschkeSubProd_compl u hz (F : Set ι)
  let B₁ := blaschkeSubProd u hz (F : Set ι)
  let B₂ := blaschkeSubProd 1 hz (F : Set ι)ᶜ
  have hev_eq : bcfZeroExtend (blaschkeSeqHInfty u hz).1 =ᶠ[𝓝 w.1]
      (bcfZeroExtend B₁.1 * bcfZeroExtend B₂.1) := by
    filter_upwards [isOpen_ball.mem_nhds w.2] with ζ hζ
    rw [Pi.mul_apply, bcfZeroExtend_of_mem _ hζ, bcfZeroExtend_of_mem _ hζ,
      bcfZeroExtend_of_mem _ hζ, hsplit]
    rfl
  have hB₂_ne : bcfZeroExtend B₂.1 w.1 ≠ 0 := by
    rw [bcfZeroExtend_of_mem _ w.2]; intro h0
    obtain ⟨⟨k, hk⟩, hzk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype (F : Set ι)ᶜ) w).mp h0
    exact hk (by simp [F, hzk])
  have hB₁_ev : bcfZeroExtend B₁.1 =ᶠ[𝓝 w.1]
      ((fun _ : ℂ ↦ (u : ℂ)) * (fun ζ ↦ ∏ k ∈ F, normalizedBlaschkeFactor (z k) ζ)) := by
    filter_upwards [isOpen_ball.mem_nhds w.2] with ζ hζ
    rw [Pi.mul_apply, bcfZeroExtend_of_mem _ hζ]
    change blaschkeSeqMap u (fun j : (F : Set ι) ↦ z j.1) ζ = _
    rw [blaschkeSeqMap_def, tprod_fintype]
    congr 1; exact Finset.prod_coe_sort F (fun k ↦ normalizedBlaschkeFactor (z k) ζ)
  rw [analyticOrderAt_congr hev_eq,
    analyticOrderAt_mul ((B₁.2.analyticOnNhd isOpen_ball) w.1 w.2)
      ((B₂.2.analyticOnNhd isOpen_ball) w.1 w.2),
    ((B₂.2.analyticOnNhd isOpen_ball) w.1 w.2).analyticOrderAt_eq_zero.mpr hB₂_ne, add_zero,
    analyticOrderAt_congr hB₁_ev,
    analyticOrderAt_mul analyticAt_const
      (Finset.analyticAt_fun_prod F fun k _ ↦ analyticAt_normalizedBlaschkeFactor (hz.1 k) w.2),
    analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u), zero_add]
  have hsum : analyticOrderAt (fun ζ ↦ ∏ k ∈ F, normalizedBlaschkeFactor (z k) ζ) w.1 =
      ∑ k ∈ F, analyticOrderAt (normalizedBlaschkeFactor (z k)) w.1 := by
    induction F using Finset.induction_on with
    | empty => simp [analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]
    | insert a s has ih =>
      simp only [Finset.prod_insert has, Finset.sum_insert has]
      change analyticOrderAt (normalizedBlaschkeFactor (z a) *
        fun ζ ↦ ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ) w.1 = _
      rw [analyticOrderAt_mul (analyticAt_normalizedBlaschkeFactor (hz.1 a) w.2)
        (Finset.analyticAt_fun_prod s fun k _ ↦ analyticAt_normalizedBlaschkeFactor (hz.1 k) w.2),
        ih]
  rw [hsum]
  have h1 : ∑ k ∈ F, analyticOrderAt (normalizedBlaschkeFactor (z k)) w.1 = ∑ _k ∈ F, (1 : ℕ∞) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hzk : z k = w.1 := by simpa [F] using hk
      rw [analyticOrderAt_normalizedBlaschkeFactor_eq (mem_ball_zero_iff.mp (hz.1 k)) w.2,
        ite_eq_left_iff.mpr fun h ↦ absurd hzk.symm h]
  rw [h1, Finset.sum_const, nsmul_one]

private lemma analyticOrderAt_schwarzSymmHInfty {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : f ≠ 0) (w : ball (0 : ℂ) 1) :
    analyticOrderAt (bcfZeroExtend (schwarzSymmHInfty f).1) w.1 =
      analyticOrderAt (bcfZeroExtend f.1) (conj w.1) := by
  have hcw : conj w.1 ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one w.2
  have hf_an : AnalyticOnNhd ℂ (bcfZeroExtend f.1) (ball (0 : ℂ) 1) := f.2.analyticOnNhd isOpen_ball
  have hf_ne : ∃ z₀ ∈ ball (0 : ℂ) 1, bcfZeroExtend f.1 z₀ ≠ 0 := by
    by_contra! hall
    exact hf (Subtype.ext (by ext z; simpa [bcfZeroExtend_of_mem f.1 z.2] using hall z.1 z.2))
  have hne_top : analyticOrderAt (bcfZeroExtend f.1) (conj w.1) ≠ ⊤ := fun htop ↦ by
    obtain ⟨z₀, hz₀_ball, hz₀_ne⟩ := hf_ne
    exact hz₀_ne (hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hcw (analyticOrderAt_eq_top.mp htop) hz₀_ball)
  cases hord : analyticOrderAt (bcfZeroExtend f.1) (conj w.1) with
  | top => exact absurd hord hne_top
  | coe n =>
    obtain ⟨g, hg_an, hg_ne, hg_ev⟩ := (hf_an (conj w.1) hcw).analyticOrderAt_eq_natCast.mp hord
    let gStar : ℂ → ℂ := fun ζ ↦ conj (g (conj ζ))
    have hgStar_an : AnalyticAt ℂ gStar w.1 := by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp
        (hg_an.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
      have hdiff : DifferentiableOn ℂ gStar (ball w.1 r) := fun ζ hζ ↦ by
        have hdist : dist (conj ζ) (conj w.1) < r := by
          rw [dist_eq_norm, ← map_sub, norm_conj, ← dist_eq_norm]; exact mem_ball.mp hζ
        have hcc : DifferentiableAt ℂ (conj ∘ g ∘ conj) ζ :=
          differentiableAt_conj_conj_iff.mpr (hr_sub hdist)
        exact hcc.differentiableWithinAt
      exact (hdiff.analyticOnNhd isOpen_ball) w.1 (mem_ball_self hr_pos)
    have hstar_ev : ∀ᶠ ζ in 𝓝 w.1,
        bcfZeroExtend (schwarzSymmHInfty f).1 ζ = (ζ - w.1) ^ n • gStar ζ := by
      filter_upwards [(Complex.continuous_conj.continuousAt (x := w.1)).eventually hg_ev] with ζ hζ
      rw [schwarzSymmHInfty_def, bcfZeroExtend_schwarzSymm, hζ, smul_eq_mul, map_mul, map_pow,
        map_sub, Complex.conj_conj, Complex.conj_conj, smul_eq_mul]
    exact ((schwarzSymmHInfty f).2.analyticOnNhd isOpen_ball w.1 w.2).analyticOrderAt_eq_natCast.mpr
      ⟨gStar, hgStar_an, star_ne_zero.mpr hg_ne, hstar_ev⟩

private lemma blaschkeSubProd_neg_eq_schwarzSymmHInfty_pos {ι : Type*} {z : ι → ℂ}
    (hz : IsBlaschkeSeq z)
    (hsymm : ∀ w : ball (0 : ℂ) 1,
      analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1) w.1 =
        analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1) (conj w.1)) :
    blaschkeSubProd 1 hz {k : ι | (z k).im < 0} =
      schwarzSymmHInfty (blaschkeSubProd 1 hz {k : ι | 0 < (z k).im}) := by
  classical
  let Spos : Set ι := {k : ι | 0 < (z k).im}
  let Sneg : Set ι := {k : ι | (z k).im < 0}
  rw [blaschkeSubProd_def, blaschkeSubProd_def, schwarzSymmHInfty_blaschkeSeqHInfty, inv_one]
  have hfib_eq : ∀ w : ball (0 : ℂ) 1, w.1.im < 0 →
      Nonempty ({j : Spos // conj (z j.1) = w.1} ≃ {j : Sneg // z j.1 = w.1}) := by
    intro w hw_neg
    have hcw : conj w.1 ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one w.2
    have hcw_pos : 0 < (conj w.1).im := by simp [hw_neg]
    have hord := hsymm w
    rw [analyticOrderAt_blaschkeSeqHInfty 1 hz w,
      analyticOrderAt_blaschkeSeqHInfty 1 hz ⟨conj w.1, hcw⟩, Nat.cast_inj] at hord
    let Fneg := (finite_fiber_blaschkeSeq hz w.1 w.2).toFinset
    let Fpos := (finite_fiber_blaschkeSeq hz (conj w.1) hcw).toFinset
    have hFpos_mem : ∀ k, k ∈ Fpos ↔ z k = conj w.1 := fun k ↦ by
      simp only [Fpos, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hFneg_mem : ∀ k, k ∈ Fneg ↔ z k = w.1 := fun k ↦ by
      simp only [Fneg, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    let he1 : {j : Spos // conj (z j.1) = w.1} ≃ Fpos :=
      { toFun := fun j ↦ ⟨j.1.1, (hFpos_mem j.1.1).mpr (by simpa using congrArg conj j.2)⟩
        invFun := fun k ↦ ⟨⟨k.1, by
          have hk : z k.1 = conj w.1 := (hFpos_mem k.1).mp k.2
          change 0 < (z k.1).im; rw [hk]; exact hcw_pos⟩, by
          rw [(hFpos_mem k.1).mp k.2, Complex.conj_conj]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let he2 : {j : Sneg // z j.1 = w.1} ≃ Fneg :=
      { toFun := fun j ↦ ⟨j.1.1, (hFneg_mem j.1.1).mpr j.2⟩
        invFun := fun k ↦ ⟨⟨k.1, by
          have hk : z k.1 = w.1 := (hFneg_mem k.1).mp k.2
          change (z k.1).im < 0; rw [hk]; exact hw_neg⟩, (hFneg_mem k.1).mp k.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Fintype.card Fpos = Fintype.card Fneg := by
      simp only [Fintype.card_coe]; exact hord.symm
    exact ⟨he1.trans ((Fintype.equivOfCardEq hcard).trans he2.symm)⟩
  let W := {w : ball (0 : ℂ) 1 // w.1.im < 0}
  let fpos : Spos → W := fun j ↦
    ⟨⟨conj (z j.1), conj_mem_ball_zero_one (hz.1 j.1)⟩, by simp [show 0 < (z j.1).im from j.2]⟩
  let fneg : Sneg → W := fun j ↦ ⟨⟨z j.1, hz.1 j.1⟩, j.2⟩
  let e_fib : ∀ w : W, {j : Spos // fpos j = w} ≃ {j : Sneg // fneg j = w} := fun w ↦
    let e1 : {j : Spos // fpos j = w} ≃ {j : Spos // conj (z j.1) = w.1.1} :=
      Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ congrArg (fun x : W ↦ x.1.1) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩
    let e2 : {j : Sneg // fneg j = w} ≃ {j : Sneg // z j.1 = w.1.1} :=
      Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ congrArg (fun x : W ↦ x.1.1) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩
    e1.trans ((Classical.choice (hfib_eq w.1 w.2)).trans e2.symm)
  let e : Spos ≃ Sneg :=
    (Equiv.sigmaFiberEquiv fpos).symm.trans
      ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv fneg))
  have he_val : ∀ j : Spos, z (e j).1 = conj (z j.1) := fun j ↦ by
    have h := (e_fib (fpos j) ⟨j, rfl⟩).2
    exact congrArg (fun x : W ↦ x.1.1) h
  rw [← blaschkeSeqHInfty_comp_equiv 1 (hz.subtype Sneg) e]
  apply Subtype.ext; ext w
  simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Function.comp_apply]
  congr 1; exact tprod_congr fun j ↦ by rw [he_val j]

private lemma blaschkeSeqHInfty_split_im {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) :
    blaschkeSeqHInfty u hz =
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) *
        blaschkeSubProd 1 hz {k : ι | (z k).im = 0} *
        blaschkeSubProd 1 hz {k : ι | 0 < (z k).im} *
        blaschkeSubProd 1 hz {k : ι | (z k).im < 0} := by
  let Sr : Set ι := {k : ι | (z k).im = 0}
  let Sp : Set ι := {k : ι | 0 < (z k).im}
  let Sn : Set ι := {k : ι | (z k).im < 0}
  have hu : blaschkeSeqHInfty u hz =
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * blaschkeSeqHInfty 1 hz := by
    apply Subtype.ext; ext w
    simp [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Algebra.algebraMap_eq_smul_one]
  have huniv : Sr ∪ (Sp ∪ Sn) = Set.univ := by
    ext k; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Sr, Sp, Sn]
    rcases lt_trichotomy (z k).im 0 with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint Sr (Sp ∪ Sn) := Set.disjoint_left.mpr fun k hkr hkpn ↦ by
    rcases hkpn with hkp | hkn
    · linarith [show (z k).im = 0 from hkr, show 0 < (z k).im from hkp]
    · linarith [show (z k).im = 0 from hkr, show (z k).im < 0 from hkn]
  have hd2 : Disjoint Sp Sn := Set.disjoint_left.mpr fun k hkp hkn ↦
    lt_asymm (show 0 < (z k).im from hkp) (show (z k).im < 0 from hkn)
  rw [hu, ← blaschkeSubProd_univ 1 hz, ← huniv,
    blaschkeSubProd_union_disjoint 1 hz hd1, blaschkeSubProd_union_disjoint 1 hz hd2]
  ring

/-- **Real-Symmetric Blaschke Decomposition**: every nonzero $f \in H^\infty_{\mathbb{R}}(B(0, 1))$
factors as $f = (c \cdot C \cdot C^*) \cdot G$ where $c \in H^\infty_{\mathbb{R}}(B(0, 1))$ is a
Blaschke element with purely real zeros (with $c = 1$ if $f$ has no real zeros),
$C \in H^\infty_b(B(0, 1))$ is a Blaschke element with purely upper-half-plane zeros, and
$G \in H^\infty_{\mathbb{R}}(B(0, 1))$ is nowhere vanishing on $B(0, 1)$ with $\|G\| \le \|f\|$. -/
theorem exists_real_blaschke_decomp (f : HInftyRealSubalg) (hf : f ≠ 0) :
    ∃ (c : HInftyRealSubalg) (C : HInftyBanachAlg (ball (0 : ℂ) 1)) (G : HInftyRealSubalg),
      IsBlaschkeElement c.1 ∧
      (∀ z : ball (0 : ℂ) 1, c.1.1 z = 0 → z.1.im = 0) ∧
      ((∀ z : ball (0 : ℂ) 1, f.1.1 z = 0 → z.1.im ≠ 0) → c = 1) ∧
      IsBlaschkeElement C ∧
      (∀ z : ball (0 : ℂ) 1, C.1 z = 0 → 0 < z.1.im) ∧
      (∀ z : ball (0 : ℂ) 1, G.1.1 z ≠ 0) ∧
      ‖G‖ ≤ ‖f‖ ∧
      f.1 = (c.1 * C * schwarzSymmHInfty C) * G.1 := by
  have hf1 : f.1 ≠ 0 := fun h ↦ hf (Subtype.ext h)
  obtain ⟨B, g₀, hB_bl, hfac, hg₀_ne, hg₀_norm, _⟩ := exists_blaschke_mul_nonvanishing hf1
  obtain ⟨ι, hι, u, z, hz, rfl⟩ := exists_countable_blaschkeSeqHInfty_of_isBlaschkeElement hB_bl
  have hord_eq : ∀ w : ball (0 : ℂ) 1,
      analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1) w.1 =
        analyticOrderAt (bcfZeroExtend f.1.1) w.1 := fun w ↦ by
    have hfac' : f.1 = blaschkeSeqHInfty 1 hz *
        (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * g₀) := by
      rw [hfac, ← mul_assoc]; congr 1
      apply Subtype.ext; ext ζ
      simp [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Algebra.algebraMap_eq_smul_one]
    have hev : bcfZeroExtend f.1.1 =ᶠ[𝓝 w.1]
        (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1 *
          bcfZeroExtend (algebraMap ℂ _ (u : ℂ) * g₀).1) := by
      filter_upwards [isOpen_ball.mem_nhds w.2] with ζ hζ
      rw [Pi.mul_apply, bcfZeroExtend_of_mem _ hζ, bcfZeroExtend_of_mem _ hζ,
        bcfZeroExtend_of_mem _ hζ, hfac']
      rfl
    have h2_ne : bcfZeroExtend (algebraMap ℂ _ (u : ℂ) * g₀).1 w.1 ≠ 0 := by
      rw [bcfZeroExtend_of_mem _ w.2]
      exact mul_ne_zero (Circle.coe_ne_zero u) (hg₀_ne w)
    have h2_an : AnalyticAt ℂ (bcfZeroExtend (algebraMap ℂ _ (u : ℂ) * g₀).1) w.1 :=
      ((algebraMap ℂ _ (u : ℂ) * g₀).2.analyticOnNhd isOpen_ball) w.1 w.2
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_mul (((blaschkeSeqHInfty 1 hz).2.analyticOnNhd isOpen_ball) w.1 w.2) h2_an,
      h2_an.analyticOrderAt_eq_zero.mpr h2_ne, add_zero]
  have hsymm_ord : ∀ w : ball (0 : ℂ) 1,
      analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1) w.1 =
        analyticOrderAt (bcfZeroExtend (blaschkeSeqHInfty 1 hz).1) (conj w.1) := fun w ↦ by
    rw [hord_eq w, hord_eq ⟨conj w.1, conj_mem_ball_zero_one w.2⟩,
      ← analyticOrderAt_schwarzSymmHInfty hf1 w, isSchwarzSymmetric_iff.mp f.2]
  let Sr : Set ι := {k : ι | (z k).im = 0}
  let Sp : Set ι := {k : ι | 0 < (z k).im}
  let c : HInftyRealSubalg :=
    ⟨blaschkeSubProd 1 hz Sr,
      isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero (hz.subtype Sr) fun j ↦ j.2⟩
  let C : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd 1 hz Sp
  have hSn_eq := blaschkeSubProd_neg_eq_schwarzSymmHInfty_pos hz hsymm_ord
  let G₀ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) * g₀
  have hfac_full : f.1 = (c.1 * C * schwarzSymmHInfty C) * G₀ := by
    rw [hfac, blaschkeSeqHInfty_split_im u hz, hSn_eq]; dsimp only [c, C, G₀]; ring
  have hP_symm : IsSchwarzSymmetric (c.1 * C * schwarzSymmHInfty C) := by
    rw [isSchwarzSymmetric_iff, map_mul, map_mul, isSchwarzSymmetric_iff.mp c.2,
      schwarzSymmHInfty_schwarzSymmHInfty]; ring
  have hP_ne : c.1 * C * schwarzSymmHInfty C ≠ 0 := fun h0 ↦ hf1 (by rw [hfac_full, h0, zero_mul])
  have hG₀_symm : IsSchwarzSymmetric G₀ := by
    rw [isSchwarzSymmetric_iff]
    refine hInfty_mul_left_cancel hP_ne ?_
    calc (c.1 * C * schwarzSymmHInfty C) * schwarzSymmHInfty G₀
        = schwarzSymmHInfty ((c.1 * C * schwarzSymmHInfty C) * G₀) := by
          have hm := map_mul schwarzSymmHInfty (c.1 * C * schwarzSymmHInfty C) G₀
          rw [isSchwarzSymmetric_iff.mp hP_symm] at hm
          exact hm.symm
      _ = schwarzSymmHInfty f.1 := by rw [← hfac_full]
      _ = f.1 := isSchwarzSymmetric_iff.mp f.2
      _ = (c.1 * C * schwarzSymmHInfty C) * G₀ := hfac_full
  let G : HInftyRealSubalg := ⟨G₀, hG₀_symm⟩
  have hG_norm : ‖G‖ ≤ ‖f‖ := by
    change ‖G₀‖ ≤ ‖f.1‖
    calc ‖G₀‖ ≤ ‖algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)‖ * ‖g₀‖ := norm_mul_le _ _
      _ = ‖g₀‖ := by
          rw [Algebra.algebraMap_eq_smul_one, norm_smul, Circle.norm_coe, one_mul,
            norm_one_hInftyBanachAlg_ball, one_mul]
      _ ≤ ‖f.1‖ := hg₀_norm
  refine ⟨c, C, G, isBlaschkeElement_blaschkeSubProd 1 hz Sr, ?_, ?_,
    isBlaschkeElement_blaschkeSubProd 1 hz Sp, ?_,
    fun w ↦ mul_ne_zero (Circle.coe_ne_zero u) (hg₀_ne w), hG_norm, hfac_full⟩
  · intro w hw
    obtain ⟨⟨k, hk⟩, hzk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype Sr) w).mp hw
    rw [hzk]; exact hk
  · intro hnoreal
    have hSr_empty : Sr = ∅ := by
      ext k; simp only [Set.mem_empty_iff_false, iff_false]; intro hkr
      have hf0 : f.1.1 ⟨z k, hz.1 k⟩ = 0 := by
        rw [hfac]
        change (blaschkeSeqHInfty u hz).1 ⟨z k, hz.1 k⟩ * g₀.1 ⟨z k, hz.1 k⟩ = 0
        rw [(coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩, zero_mul]
      exact hnoreal ⟨z k, hz.1 k⟩ hf0 hkr
    apply Subtype.ext
    change blaschkeSubProd 1 hz Sr = 1
    rw [hSr_empty, blaschkeSubProd_empty, Circle.coe_one, map_one]
  · intro w hw
    obtain ⟨⟨k, hk⟩, hzk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype Sp) w).mp hw
    rw [hzk]; exact hk

/-- **Real-Symmetric CNBP Decomposition**: every Schwarz-symmetric Carleson--Newman Blaschke
product $B \in H^\infty_{\mathbb{R}}(B(0, 1))$ factors as $B = p \cdot b \cdot b^*$ where
$p \in H^\infty_{\mathbb{R}}(B(0, 1))$ is a real-zero CNBP and $b \in H^\infty_b(B(0, 1))$ is an
upper-half-plane CNBP. -/
theorem exists_real_cnbp_decomp (B : HInftyRealSubalg) (hB : IsCarlesonNewmanBlaschke B.1) :
    ∃ (p : HInftyRealSubalg) (b : HInftyBanachAlg (ball (0 : ℂ) 1)),
      IsCarlesonNewmanBlaschke p.1 ∧
      (∀ z : ball (0 : ℂ) 1, p.1.1 z = 0 → z.1.im = 0) ∧
      IsCarlesonNewmanBlaschke b ∧
      (∀ z : ball (0 : ℂ) 1, b.1 z = 0 → 0 < z.1.im) ∧
      B.1 = p.1 * b * schwarzSymmHInfty b := by
  have hB_ne : B ≠ 0 := fun h0 ↦ not_isInnerElement_zero (by simpa [h0] using hB.isInnerElement)
  obtain ⟨p₀, b, G, hp₀_bl, hp₀_real, _, hb_bl, hb_uhp, hG_ne, hG_norm, hfac⟩ :=
    exists_real_blaschke_decomp B hB_ne
  have hsb_bl : IsBlaschkeElement (schwarzSymmHInfty b) := by
    obtain ⟨ι, hι, u, z, hz, rfl⟩ := exists_countable_blaschkeSeqHInfty_of_isBlaschkeElement hb_bl
    rw [schwarzSymmHInfty_blaschkeSeqHInfty]
    exact isBlaschkeElement_blaschkeSeqHInfty u⁻¹ (isBlaschkeSeq_conj hz)
  have hP_in : IsInnerElement (p₀.1 * b * schwarzSymmHInfty b) :=
    (hp₀_bl.isInnerElement.mul hb_bl.isInnerElement).mul hsb_bl.isInnerElement
  have hG_in : IsInnerElement G.1 := by
    refine ⟨hG_norm.trans hB.norm_le_one, ?_⟩
    filter_upwards [hB.isInnerElement.2, hP_in.2, fatouRadialLimitProperty G.1]
      with t ⟨LB, hLB, hLB_n⟩ ⟨LP, hLP, hLP_n⟩ ⟨LG, hLG⟩
    have hmul : LP * LG = LB := by
      have h1 := (hLP.mul hLG).radialBoundaryValue_eq
      rw [← hfac, hLB.radialBoundaryValue_eq] at h1
      exact h1.symm
    refine ⟨LG, hLG, ?_⟩
    have hn : ‖LP‖ * ‖LG‖ = ‖LB‖ := by rw [← norm_mul, hmul]
    rw [hLP_n, hLB_n, one_mul] at hn; exact hn
  have hB_triv : ∀ φ ∈ trivialGleasonLocus, φ B.1 ≠ 0 :=
    (isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero hB.isInnerElement).mp hB
  have hfac_triv : ∀ φ ∈ trivialGleasonLocus,
      φ p₀.1 ≠ 0 ∧ φ b ≠ 0 ∧ φ G.1 ≠ 0 := fun φ hφ ↦ by
    have h0 := hB_triv φ hφ
    rw [hfac, map_mul, map_mul, map_mul] at h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := left_ne_zero_of_mul h1
    exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2, right_ne_zero_of_mul h0⟩
  have hp₀_cnbp : IsCarlesonNewmanBlaschke p₀.1 :=
    (isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero hp₀_bl.isInnerElement).mpr
      fun φ hφ ↦ (hfac_triv φ hφ).1
  have hb_cnbp : IsCarlesonNewmanBlaschke b :=
    (isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero hb_bl.isInnerElement).mpr
      fun φ hφ ↦ (hfac_triv φ hφ).2.1
  have hG_cnbp : IsCarlesonNewmanBlaschke G.1 :=
    (isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero hG_in).mpr
      fun φ hφ ↦ (hfac_triv φ hφ).2.2
  refine ⟨G * p₀, b, hG_cnbp.mul hp₀_cnbp, fun z hz ↦ ?_, hb_cnbp, hb_uhp, ?_⟩
  · change G.1.1 z * p₀.1.1 z = 0 at hz
    exact hp₀_real z ((mul_eq_zero.mp hz).resolve_left (hG_ne z))
  · change B.1 = (G.1 * p₀.1) * b * schwarzSymmHInfty b
    rw [hfac]; ring

/-- For any real-zero Blaschke element $c \in H^\infty_{\mathbb{R}}(B(0, 1))$ and any
$r \in (0, 1)$, the real Frostman shift $c_r = (c - r)/(1 - r c)$ lies in
$H^\infty_{\mathbb{R}}(B(0, 1))$ and belongs to the Carleson--Newman class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_frostmanShift_real_mem_HInftyRealSubalg
    (c : HInftyRealSubalg) (hc : IsBlaschkeElement c.1)
    (hreal : ∀ z : ball (0 : ℂ) 1, c.1.1 z = 0 → z.1.im = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    frostmanShift
        ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2⟩
        c.1 hc.norm_le_one ∈ HInftyRealSubalg ∧
      IsCarlesonNewmanBlaschke (frostmanShift
        ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2⟩
        c.1 hc.norm_le_one) := by
  let rw : ball (0 : ℂ) 1 :=
    ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2⟩
  refine ⟨?_, isCarlesonNewmanBlaschke_real_frostmanShift hc hreal hr⟩
  rw [mem_HInftyRealSubalg_iff, isSchwarzSymmetric_iff]
  apply Subtype.ext; ext z
  rw [coe_schwarzSymmHInfty_apply, coe_frostmanShift_apply, coe_frostmanShift_apply]
  have hc_symm : conj (c.1.1 ⟨conj z.1, conj_mem_ball_zero_one z.2⟩) = c.1.1 z := by
    simpa [coe_schwarzSymmHInfty_apply] using
      congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 z) (isSchwarzSymmetric_iff.mp c.2)
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, hc_symm]

/-- **CNBP-times-symmetric-square approximation in $H^\infty_{\mathbb{R}}(B(0, 1))$**: every
$\varphi \in H^\infty_{\mathbb{R}}(B(0, 1))$ can be approximated within any $\varepsilon > 0$ by
$p \cdot (H \cdot H^*)$, where $p \in H^\infty_{\mathbb{R}}(B(0, 1))$ is a real-zero CNBP and
$H \in H^\infty_b(B(0, 1))$ has no real zeros in $B(0, 1)$. -/
theorem exists_real_approx_cnbp_mul_symmSq (φ : HInftyRealSubalg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : HInftyRealSubalg) (H : HInftyBanachAlg (ball (0 : ℂ) 1)),
      IsCarlesonNewmanBlaschke p.1 ∧
      (∀ z : ball (0 : ℂ) 1, p.1.1 z = 0 → z.1.im = 0) ∧
      (∀ z : ball (0 : ℂ) 1, H.1 z = 0 → z.1.im ≠ 0) ∧
      ‖φ.1 - p.1 * (H * schwarzSymmHInfty H)‖ < ε := by
  by_cases hφ : φ = 0
  · subst hφ
    let s : ℝ := Real.sqrt (ε / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (half_pos hε)
    let H : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (s : ℂ)
    have hHH : H * schwarzSymmHInfty H =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ((ε / 2 : ℝ) : ℂ) := by
      apply Subtype.ext; ext z
      simp only [H, Algebra.algebraMap_eq_smul_one]
      change ((s : ℂ) * 1) * (conj ((s : ℂ) * 1)) = ((ε / 2 : ℝ) : ℂ) * 1
      rw [mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (half_pos hε).le,
        mul_one]
    refine ⟨1, H, isCarlesonNewmanBlaschke_one, fun z hz ↦ by simp at hz, fun z hz ↦ ?_, ?_⟩
    · exfalso
      exact hs_pos.ne' (Complex.ofReal_eq_zero.mp
        (by simpa [H, Algebra.algebraMap_eq_smul_one] using hz))
    · change ‖(0 : HInftyBanachAlg (ball (0 : ℂ) 1)) - 1 * (H * schwarzSymmHInfty H)‖ < ε
      rw [zero_sub, norm_neg, one_mul, hHH, Algebra.algebraMap_eq_smul_one, norm_smul,
        norm_one_hInftyBanachAlg_ball, mul_one, Complex.norm_of_nonneg (half_pos hε).le]
      linarith
  · obtain ⟨c, C, G, hc_bl, hc_real, _, hC_bl, hC_uhp, hG_ne, _, hfac⟩ :=
      exists_real_blaschke_decomp φ hφ
    let M : ℝ := ‖G‖ + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg G]
    let r : ℝ := min (1 / 2) (ε / (5 * M))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_lt1 : r < 1 := by linarith [min_le_left (1 / 2) (ε / (5 * M))]
    let rw_pt : ball (0 : ℂ) 1 :=
      ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt1⟩
    obtain ⟨hcr_mem, hcr_cnbp⟩ :=
      isCarlesonNewmanBlaschke_frostmanShift_real_mem_HInftyRealSubalg c hc_bl hc_real
        ⟨hr_pos, hr_lt1⟩
    let cr : HInftyRealSubalg := ⟨frostmanShift rw_pt c.1 hc_bl.norm_le_one, hcr_mem⟩
    obtain ⟨p₀, b, hp₀_cnbp, hp₀_real, _, hb_uhp, hcr_fac⟩ := exists_real_cnbp_decomp cr hcr_cnbp
    have hcr_err : ‖c.1 - cr.1‖ * ‖C * schwarzSymmHInfty C * G.1‖ < ε := by
      have h1 : ‖c.1 - cr.1‖ ≤ 2 * r / (1 - r) := by
        have hsub := norm_sub_frostmanShift_le rw_pt c.1 hc_bl.norm_le_one
        have hrn : ‖rw_pt.1‖ = r := Complex.norm_of_nonneg hr_pos.le
        rwa [hrn] at hsub
      have h2 : 2 * r / (1 - r) ≤ 4 * r := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [min_le_left (1 / 2) (ε / (5 * M))]
      have h3 : ‖C * schwarzSymmHInfty C * G.1‖ ≤ ‖G‖ := by
        calc ‖C * schwarzSymmHInfty C * G.1‖
            ≤ ‖C * schwarzSymmHInfty C‖ * ‖G.1‖ := norm_mul_le _ _
          _ ≤ (‖C‖ * ‖schwarzSymmHInfty C‖) * ‖G.1‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * ‖G.1‖ := by
              rw [norm_schwarzSymmHInfty]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hC_bl.norm_le_one hC_bl.norm_le_one (norm_nonneg _) zero_le_one)
                (norm_nonneg _)
          _ = ‖G‖ := by rw [one_mul, one_mul]; rfl
      have h4 : 4 * r * M ≤ 4 / 5 * ε := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (ε / (5 * M)))
            (by norm_num : (0 : ℝ) ≤ 4))
          hM_pos.le
        have hsimp : 4 * (ε / (5 * M)) * M = 4 / 5 * ε := by field_simp [hM_pos.ne']
        linarith
      have h5 : ‖c.1 - cr.1‖ * ‖C * schwarzSymmHInfty C * G.1‖ ≤ 4 * r * ‖G‖ :=
        mul_le_mul (h1.trans h2) h3 (norm_nonneg _) (by positivity)
      dsimp only [M] at h4; nlinarith
    rcases exists_real_sq_eq_or_neg_of_forall_ne_zero G hG_ne with ⟨g, hg_sq⟩ | ⟨g, hg_sq⟩
    · let H : HInftyBanachAlg (ball (0 : ℂ) 1) := b * C * g.1
      have hH_symm : p₀.1 * (H * schwarzSymmHInfty H) =
          cr.1 * (C * schwarzSymmHInfty C * G.1) := by
        have hg2 : g.1 * g.1 = G.1 := by rw [← sq]; exact congrArg Subtype.val hg_sq
        dsimp only [H]
        rw [map_mul, map_mul, isSchwarzSymmetric_iff.mp g.2, hcr_fac]
        calc p₀.1 * (b * C * g.1 * (schwarzSymmHInfty b * schwarzSymmHInfty C * g.1))
            = (p₀.1 * b * schwarzSymmHInfty b) * (C * schwarzSymmHInfty C) * (g.1 * g.1) := by ring
          _ = p₀.1 * b * schwarzSymmHInfty b * (C * schwarzSymmHInfty C * G.1) := by
            rw [hg2]; ring
      refine ⟨p₀, H, hp₀_cnbp, hp₀_real, fun z hz ↦ ?_, ?_⟩
      · change (b.1 z * C.1 z) * g.1.1 z = 0 at hz
        have hg_ne : g.1.1 z ≠ 0 := fun h0 ↦ hG_ne z (by
          simpa [sq, h0] using (congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 z)
            (congrArg Subtype.val hg_sq)).symm)
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hg_ne) with hb0 | hC0
        · exact (hb_uhp z hb0).ne'
        · exact (hC_uhp z hC0).ne'
      · rw [show φ.1 - p₀.1 * (H * schwarzSymmHInfty H) =
          (c.1 - cr.1) * (C * schwarzSymmHInfty C * G.1) by rw [hfac, hH_symm]; ring]
        exact (norm_mul_le _ _).trans_lt hcr_err
    · let p : HInftyRealSubalg := -p₀
      have hp_cnbp : IsCarlesonNewmanBlaschke p.1 := by
        have heq : p.1 = algebraMap ℂ _ ((-1 : Circle) : ℂ) * p₀.1 := by
          apply Subtype.ext; ext z; simp [p, Algebra.algebraMap_eq_smul_one]
        rw [heq]
        exact (isInterpolatingBlaschkeElement_algebraMap (-1)).isCarlesonNewmanBlaschke.mul hp₀_cnbp
      let H : HInftyBanachAlg (ball (0 : ℂ) 1) := b * C * g.1
      have hH_symm : p.1 * (H * schwarzSymmHInfty H) =
          cr.1 * (C * schwarzSymmHInfty C * G.1) := by
        have hg2 : g.1 * g.1 = -G.1 := by rw [← sq]; exact congrArg Subtype.val hg_sq
        change (-p₀.1) * (b * C * g.1 * schwarzSymmHInfty (b * C * g.1)) = _
        rw [map_mul, map_mul, isSchwarzSymmetric_iff.mp g.2, hcr_fac]
        calc (-p₀.1) * (b * C * g.1 * (schwarzSymmHInfty b * schwarzSymmHInfty C * g.1))
            = -(p₀.1 * b * schwarzSymmHInfty b) * (C * schwarzSymmHInfty C) * (g.1 * g.1) := by ring
          _ = p₀.1 * b * schwarzSymmHInfty b * (C * schwarzSymmHInfty C * G.1) := by
            rw [hg2]; ring
      refine ⟨p, H, hp_cnbp, fun z hz ↦ hp₀_real z (neg_eq_zero.mp hz), fun z hz ↦ ?_, ?_⟩
      · change (b.1 z * C.1 z) * g.1.1 z = 0 at hz
        have hg_ne : g.1.1 z ≠ 0 := fun h0 ↦ by
          have hneg0 : (-G.1).1 z = 0 := by
            simpa [sq, h0] using (congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 z)
              (congrArg Subtype.val hg_sq)).symm
          exact hG_ne z (neg_eq_zero.mp hneg0)
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hg_ne) with hb0 | hC0
        · exact (hb_uhp z hb0).ne'
        · exact (hC_uhp z hC0).ne'
      · rw [show φ.1 - p.1 * (H * schwarzSymmHInfty H) =
          (c.1 - cr.1) * (C * schwarzSymmHInfty C * G.1) by rw [hfac, hH_symm]; ring]
        exact (norm_mul_le _ _).trans_lt hcr_err

end RealBlaschkeFactorization

/-! ### 3. Simple-Zero Blaschke Divisibility and Real-Zero Partition -/

section SimpleZeroDivisibilityAndPartition

private lemma norm_le_of_eq_finiteBlaschke_mul {u : Circle} {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {g Q : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1))
    (hg_le : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ M)
    (hfac : ∀ w ∈ ball (0 : ℂ) 1, g w = blaschkeProduct u A w * Q w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖Q z‖ ≤ M := by
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  have hB_ucont : UniformContinuousOn (blaschkeProduct u A) (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (analyticOnNhd_blaschkeProduct_closedBall u hA').continuousOn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := by linarith [min_le_left (1 / 2) (ε / (2 * (M + 1)))]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hB_ucont η hη_pos
  let r : ℝ := max ((‖z‖ + 1) / 2) (max (1 / 2) (1 - δ / 2))
  have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_gt_z : ‖z‖ < r := (by linarith : ‖z‖ < (‖z‖ + 1) / 2).trans_le (le_max_left _ _)
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt_z
  have hr_lt1 : r < 1 := max_lt (by linarith) (max_lt (by norm_num) (by linarith))
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖Q w‖ ≤ M / (1 - η) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw]; exact hr_lt1
    let w₁ : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
    have hw₁_norm : ‖w₁‖ = 1 := by
      dsimp only [w₁]
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hw,
        inv_mul_cancel₀ hr_pos.ne']
    have hdist : dist w w₁ < δ := by
      rw [dist_eq_norm]
      have hsub : w - w₁ = -(((1 - r : ℝ) : ℂ) * w₁) := by
        dsimp only [w₁]; push_cast
        have h1 : (r : ℂ) * ((r : ℂ)⁻¹ * w) = w := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
        linear_combination -h1
      rw [hsub, norm_neg, norm_mul, hw₁_norm, mul_one, Complex.norm_of_nonneg (by linarith)]
      have h1r : 1 - δ / 2 ≤ r :=
        (le_max_right (1 / 2) (1 - δ / 2)).trans (le_max_right ((‖z‖ + 1) / 2) _)
      linarith
    have hBw_dist := hδ w (ball_subset_closedBall hw_ball) w₁
      (by rw [mem_closedBall_zero_iff, hw₁_norm]) hdist
    have hBw₁_norm := norm_blaschkeProduct_eq_one u hA' (mem_sphere_zero_iff_norm.mpr hw₁_norm)
    have hBw_ge : 1 - η ≤ ‖blaschkeProduct u A w‖ := by
      rw [dist_eq_norm] at hBw_dist
      have htri := norm_sub_norm_le (blaschkeProduct u A w₁) (blaschkeProduct u A w)
      rw [norm_sub_rev, hBw₁_norm] at htri; linarith
    rw [le_div_iff₀ (sub_pos.mpr hη_lt1)]
    calc ‖Q w‖ * (1 - η) ≤ ‖Q w‖ * ‖blaschkeProduct u A w‖ :=
          mul_le_mul_of_nonneg_left hBw_ge (norm_nonneg _)
      _ = ‖blaschkeProduct u A w * Q w‖ := by rw [norm_mul, mul_comm]
      _ = ‖g w‖ := by rw [← hfac w hw_ball]
      _ ≤ M := hg_le w hw_ball
  have hQ_r : ‖Q z‖ ≤ M / (1 - η) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hQ_diff.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt1))).diffContOnCl)
      hfront (subset_closure (mem_ball_zero_iff.mpr hr_gt_z))
  refine hQ_r.trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hη_lt1)]
  have h1 : η * (M + 1) ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * (M + 1))))
      (by linarith : 0 ≤ M + 1)
    have hsimp : ε / (2 * (M + 1)) * (M + 1) = ε / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
    linarith
  nlinarith [min_le_left (1 / 2) (ε / (2 * (M + 1)))]

/-- **Simple-zero Blaschke divisibility**: if $B \in H^\infty_b(B(0, 1))$ is a Blaschke element
whose zeros in $B(0, 1)$ are all simple (`deriv (bcfZeroExtend B.1) z.1 ≠ 0`) and
$g \in H^\infty_b(B(0, 1))$ vanishes on every zero of $B$, then there exists
$q \in H^\infty_b(B(0, 1))$ with $g = B \cdot q$; moreover, if both $B$ and $g$ are
Schwarz-symmetric, then $q$ is Schwarz-symmetric. -/
theorem exists_mul_eq_of_simple_blaschke_zero_subset
    {B g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (hsimple : ∀ z : ball (0 : ℂ) 1, B.1 z = 0 → deriv (bcfZeroExtend B.1) z.1 ≠ 0)
    (hsub : ∀ z : ball (0 : ℂ) 1, B.1 z = 0 → g.1 z = 0) :
    ∃ q : HInftyBanachAlg (ball (0 : ℂ) 1),
      g = B * q ∧ (IsSchwarzSymmetric B → IsSchwarzSymmetric g → IsSchwarzSymmetric q) := by
  classical
  let Q : ℂ → ℂ := fun z ↦
    if bcfZeroExtend B.1 z = 0 then
      deriv (bcfZeroExtend g.1) z / deriv (bcfZeroExtend B.1) z
    else
      bcfZeroExtend g.1 z / bcfZeroExtend B.1 z
  have hQ_mul : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend g.1 z = bcfZeroExtend B.1 z * Q z := by
    intro z hz; dsimp only [Q]
    split_ifs with h0
    · rw [h0, zero_mul, bcfZeroExtend_of_mem g.1 hz]
      rw [bcfZeroExtend_of_mem B.1 hz] at h0; exact hsub ⟨z, hz⟩ h0
    · exact (mul_div_cancel₀ _ h0).symm
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) := by
    intro z₀ hz₀
    by_cases h0 : bcfZeroExtend B.1 z₀ = 0
    · have hdB_ne : deriv (bcfZeroExtend B.1) z₀ ≠ 0 := by
        rw [bcfZeroExtend_of_mem B.1 hz₀] at h0; exact hsimple ⟨z₀, hz₀⟩ h0
      have hdslB_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds hz₀)).mpr B.2
      have hdslg_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds hz₀)).mpr g.2
      have hdslB_ne : dslope (bcfZeroExtend B.1) z₀ z₀ ≠ 0 := by rwa [dslope_same]
      have hdslB_ev :=
        (hdslB_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).eventually_ne hdslB_ne
      have hg0 : bcfZeroExtend g.1 z₀ = 0 := by
        rw [bcfZeroExtend_of_mem B.1 hz₀] at h0; rw [bcfZeroExtend_of_mem g.1 hz₀]
        exact hsub ⟨z₀, hz₀⟩ h0
      have hQ_ev : Q =ᶠ[𝓝 z₀]
          fun z ↦ dslope (bcfZeroExtend g.1) z₀ z / dslope (bcfZeroExtend B.1) z₀ z := by
        filter_upwards [hdslB_ev, isOpen_ball.mem_nhds hz₀] with z hz_ne _
        by_cases hzz : z = z₀
        · subst hzz; simp only [Q, h0, ↓reduceIte, dslope_same]
        · have hB_eq : bcfZeroExtend B.1 z = (z - z₀) * dslope (bcfZeroExtend B.1) z₀ z := by
            have h := sub_smul_dslope (bcfZeroExtend B.1) z₀ z
            rw [h0, sub_zero, smul_eq_mul] at h; exact h.symm
          have hg_eq : bcfZeroExtend g.1 z = (z - z₀) * dslope (bcfZeroExtend g.1) z₀ z := by
            have h := sub_smul_dslope (bcfZeroExtend g.1) z₀ z
            rw [hg0, sub_zero, smul_eq_mul] at h; exact h.symm
          have hBz_ne : bcfZeroExtend B.1 z ≠ 0 := by
            rw [hB_eq]; exact mul_ne_zero (sub_ne_zero.mpr hzz) hz_ne
          dsimp only [Q]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hBz_ne, hB_eq, hg_eq]
          exact mul_div_mul_left _ _ (sub_ne_zero.mpr hzz)
      exact (((hdslg_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).div
        (hdslB_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)) hdslB_ne).congr_of_eventuallyEq
        hQ_ev).differentiableWithinAt
    · have hQ_ev : Q =ᶠ[𝓝 z₀] fun z ↦ bcfZeroExtend g.1 z / bcfZeroExtend B.1 z :=
        ((B.2.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).eventually_ne h0).mono
          fun z hz ↦ by simp only [Q, hz, ↓reduceIte]
      exact (((g.2.differentiableAt (isOpen_ball.mem_nhds hz₀)).div
        (B.2.differentiableAt (isOpen_ball.mem_nhds hz₀)) h0).congr_of_eventuallyEq
        hQ_ev).differentiableWithinAt
  have hQ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖Q z‖ ≤ ‖g‖ := by
    intro z hz
    rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, seq, hseq, rfl⟩
    · refine norm_le_of_eq_finiteBlaschke_mul (u := u) hA (norm_nonneg g) hQ_diff
        (fun w _ ↦ norm_bcfZeroExtend_le_norm g w) (fun w hw ↦ ?_) hz
      have h1 := hQ_mul w hw
      rwa [bcfZeroExtend_of_mem (finiteBlaschkeHInfty u hA).1 hw,
        coe_finiteBlaschkeHInfty_apply] at h1
    · have htail_le :
          ∀ N : ℕ, ‖(blaschkeSubProd 1 hseq {k : ℕ | N ≤ k}).1 ⟨z, hz⟩ * Q z‖ ≤ ‖g‖ := by
        intro N
        let SN : Set ℕ := {k : ℕ | k < N}
        let RN := blaschkeSubProd 1 hseq SNᶜ
        have hRN_eq : blaschkeSubProd 1 hseq {k : ℕ | N ≤ k} = RN := by
          congr 1; ext k; simp [SN]
        rw [hRN_eq]
        have hcomp := blaschkeSubProd_compl u hseq SN
        let eN : Fin N ≃ SN :=
          ⟨fun i ↦ ⟨i.1, i.2⟩, fun k ↦ ⟨k.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hBN_eq := (blaschkeSeqHInfty_comp_equiv u (hseq.subtype SN) eN).symm
        obtain ⟨u', hA', hfin_eq⟩ :=
          blaschkeSeqHInfty_eq_finiteBlaschkeHInfty u ((hseq.subtype SN).comp_equiv eN)
        have hbound := norm_le_of_eq_finiteBlaschke_mul (u := u') hA' (norm_nonneg g)
          (RN.2.mul hQ_diff) (fun w _ ↦ norm_bcfZeroExtend_le_norm g w) (fun w hw ↦ ?_) hz
        · simpa [bcfZeroExtend_of_mem RN.1 hz] using hbound
        · have h1 := hQ_mul w hw
          rw [bcfZeroExtend_of_mem (blaschkeSeqHInfty u hseq).1 hw, hcomp, blaschkeSubProd_def,
            hBN_eq, hfin_eq] at h1
          change bcfZeroExtend g.1 w =
            (finiteBlaschkeHInfty u' hA').1 ⟨w, hw⟩ * RN.1 ⟨w, hw⟩ * Q w at h1
          rw [coe_finiteBlaschkeHInfty_apply] at h1
          rw [h1, Pi.mul_apply, bcfZeroExtend_of_mem RN.1 hw]; ring
      have htail_one : Tendsto (fun N : ℕ ↦ ‖(blaschkeSubProd 1 hseq {k : ℕ | N ≤ k}).1 ⟨z, hz⟩‖)
          atTop (𝓝 1) := by
        have hlog_sum : Summable (fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr z (seq k)) :=
          (summable_one_sub_pseudoHyperbolicExpr_sq hseq hz).of_nonneg_of_le
            (fun k ↦ sub_nonneg.mpr (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hseq.1 k))).le) fun k ↦ by
            have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hseq.1 k))
            nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg z (seq k)]
        have htail_sum : Tendsto (fun N : ℕ ↦ ∑' k : {k : ℕ // N ≤ k},
            (1 - TauCeti.pseudoHyperbolicExpr z (seq k.1))) atTop (𝓝 0) := by
          have heq : (fun N : ℕ ↦ ∑' k : {k : ℕ // N ≤ k},
                (1 - TauCeti.pseudoHyperbolicExpr z (seq k.1))) =
              fun N : ℕ ↦ ∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr z (seq (k + N))) := by
            ext N
            let e : ℕ ≃ {k : ℕ // N ≤ k} :=
              ⟨fun k ↦ ⟨k + N, Nat.le_add_left N k⟩, fun k ↦ k.1 - N,
                fun k ↦ Nat.add_sub_cancel k N, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
            exact (e.tsum_eq _).symm
          rw [heq]
          exact tendsto_sum_nat_add (fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr z (seq k))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub htail_sum) tendsto_const_nhds
          (fun N ↦ ?_) (fun N ↦ (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
            (norm_blaschkeSeqHInfty_le_one 1 (hseq.subtype {k : ℕ | N ≤ k})))
        rw [norm_blaschkeSubProd_apply]
        have hmp := multipliable_pseudoHyperbolicExpr (hseq.subtype {k : ℕ | N ≤ k}) hz
        have hsum_N := hlog_sum.subtype (· ∈ {k : ℕ | N ≤ k})
        refine ge_of_tendsto hmp.hasProd (Eventually.of_forall fun s ↦ ?_)
        have h1 : 1 - ∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr z (seq k.1)) ≤
            ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr z (seq k.1) := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.prod_insert hat]
            have ha0 := TauCeti.pseudoHyperbolicExpr_nonneg z (seq a.1)
            have ha1 := (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hseq.1 a.1))).le
            have hst_nn : 0 ≤ ∑ k ∈ t, (1 - TauCeti.pseudoHyperbolicExpr z (seq k.1)) :=
              Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr
                (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
                  (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hseq.1 k.1))).le
            nlinarith
        have h2 := hsum_N.sum_le_tsum s fun k _ ↦ sub_nonneg.mpr
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
            (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp (hseq.1 k.1))).le
        exact (sub_le_sub_left h2 1).trans h1
      have hlim : Tendsto (fun N : ℕ ↦ ‖(blaschkeSubProd 1 hseq {k : ℕ | N ≤ k}).1 ⟨z, hz⟩ * Q z‖)
          atTop (𝓝 (1 * ‖Q z‖)) := by
        simp_rw [norm_mul]; exact htail_one.mul_const ‖Q z‖
      simpa only [one_mul] using le_of_tendsto hlim (Eventually.of_forall htail_le)
  let q : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg ⟨hQ_diff, ‖g‖, norm_nonneg g, hQ_le⟩
  have hgq : g = B * q := by
    apply Subtype.ext; ext z
    have h1 := hQ_mul z.1 z.2
    rwa [bcfZeroExtend_of_mem g.1 z.2, bcfZeroExtend_of_mem B.1 z.2] at h1
  refine ⟨q, hgq, fun hBs hgs ↦ ?_⟩
  rw [isSchwarzSymmetric_iff]
  refine hInfty_mul_left_cancel hB.ne_zero ?_
  calc B * schwarzSymmHInfty q = schwarzSymmHInfty (B * q) := by
        rw [map_mul, isSchwarzSymmetric_iff.mp hBs]
    _ = schwarzSymmHInfty g := by rw [← hgq]
    _ = g := isSchwarzSymmetric_iff.mp hgs
    _ = B * q := hgq

/-- **Simple real-zero Blaschke partition**: every real-zero Blaschke element
$B \in H^\infty_{\mathbb{R}}(B(0, 1))$ with only simple zeros splits with respect to any predicate
$P : \mathbb{R} \to \mathrm{Prop}$ as $B = B_1 \cdot B_2$ in $H^\infty_{\mathbb{R}}(B(0, 1))$,
where $B_1, B_2$ are simple real-zero Blaschke elements whose real zeros are precisely those zeros
of $B$ satisfying $P$ and $\neg P$, respectively. -/
theorem exists_real_simple_blaschke_partition
    (B : HInftyRealSubalg) (hB : IsBlaschkeElement B.1)
    (hreal : ∀ z : ball (0 : ℂ) 1, B.1.1 z = 0 → z.1.im = 0)
    (hsimple : ∀ z : ball (0 : ℂ) 1, B.1.1 z = 0 → deriv (bcfZeroExtend B.1.1) z.1 ≠ 0)
    (P : ℝ → Prop) :
    ∃ B₁ B₂ : HInftyRealSubalg,
      IsBlaschkeElement B₁.1 ∧
      IsBlaschkeElement B₂.1 ∧
      (∀ z : ball (0 : ℂ) 1, B₁.1.1 z = 0 → z.1.im = 0) ∧
      (∀ z : ball (0 : ℂ) 1, B₂.1.1 z = 0 → z.1.im = 0) ∧
      (∀ z : ball (0 : ℂ) 1, B₁.1.1 z = 0 → deriv (bcfZeroExtend B₁.1.1) z.1 ≠ 0) ∧
      (∀ z : ball (0 : ℂ) 1, B₂.1.1 z = 0 → deriv (bcfZeroExtend B₂.1.1) z.1 ≠ 0) ∧
      B = B₁ * B₂ ∧
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (B₁.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 ↔
          B.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 ∧ P x)) ∧
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (B₂.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 ↔
          B.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0 ∧ ¬ P x)) := by
  classical
  obtain ⟨ι, hι, u, z, hz, hBeq⟩ := exists_countable_blaschkeSeqHInfty_of_isBlaschkeElement hB
  have hz_real : ∀ k : ι, (z k).im = 0 := fun k ↦
    hreal ⟨z k, hz.1 k⟩ (by
      rw [hBeq]; exact (coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩)
  have hB1_symm : IsSchwarzSymmetric (blaschkeSeqHInfty 1 hz) :=
    isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero hz hz_real
  have hB_scale : B.1 = algebraMap ℂ _ (u : ℂ) * blaschkeSeqHInfty 1 hz := by
    rw [hBeq]; apply Subtype.ext; ext w
    simp [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Algebra.algebraMap_eq_smul_one]
  have hu_symm : IsSchwarzSymmetric
      (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) := by
    rw [isSchwarzSymmetric_iff]
    refine hInfty_mul_left_cancel (isBlaschkeElement_blaschkeSeqHInfty 1 hz).ne_zero ?_
    have hmul : blaschkeSeqHInfty 1 hz * algebraMap ℂ _ (u : ℂ) = B.1 := by rw [hB_scale, mul_comm]
    calc blaschkeSeqHInfty 1 hz * schwarzSymmHInfty (algebraMap ℂ _ (u : ℂ))
        = schwarzSymmHInfty (blaschkeSeqHInfty 1 hz * algebraMap ℂ _ (u : ℂ)) := by
          rw [map_mul, isSchwarzSymmetric_iff.mp hB1_symm]
      _ = schwarzSymmHInfty B.1 := by rw [hmul]
      _ = B.1 := isSchwarzSymmetric_iff.mp B.2
      _ = blaschkeSeqHInfty 1 hz * algebraMap ℂ _ (u : ℂ) := hmul.symm
  let S₁ : Set ι := {k : ι | P (z k).re}
  let B₁₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd u hz S₁
  let B₂₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd 1 hz S₁ᶜ
  have hB₁₀_symm : IsSchwarzSymmetric B₁₀ := by
    have hB₁₀_eq : B₁₀ = algebraMap ℂ _ (u : ℂ) * blaschkeSubProd 1 hz S₁ := by
      apply Subtype.ext; ext w
      simp [B₁₀, blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
        Algebra.algebraMap_eq_smul_one]
    rw [hB₁₀_eq, isSchwarzSymmetric_iff, map_mul, isSchwarzSymmetric_iff.mp hu_symm,
      blaschkeSubProd_def, isSchwarzSymmetric_iff.mp
        (isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero (hz.subtype S₁)
          fun j ↦ hz_real j.1)]
  let B₁ : HInftyRealSubalg := ⟨B₁₀, hB₁₀_symm⟩
  let B₂ : HInftyRealSubalg :=
    ⟨B₂₀, isSchwarzSymmetric_blaschkeSeqHInfty_one_of_im_eq_zero (hz.subtype S₁ᶜ)
      fun j ↦ hz_real j.1⟩
  have hmul : B = B₁ * B₂ := Subtype.ext (by rw [hBeq]; exact blaschkeSubProd_compl u hz S₁)
  have hderiv_mul : ∀ z : ball (0 : ℂ) 1,
      deriv (bcfZeroExtend B.1.1) z.1 =
        deriv (bcfZeroExtend B₁.1.1) z.1 * B₂.1.1 z +
          B₁.1.1 z * deriv (bcfZeroExtend B₂.1.1) z.1 := fun z ↦ by
    have hev : bcfZeroExtend B.1.1 =ᶠ[𝓝 z.1]
        (bcfZeroExtend B₁.1.1 * bcfZeroExtend B₂.1.1) := by
      filter_upwards [isOpen_ball.mem_nhds z.2] with ζ hζ
      rw [Pi.mul_apply, bcfZeroExtend_of_mem _ hζ, bcfZeroExtend_of_mem _ hζ,
        bcfZeroExtend_of_mem _ hζ, hmul]
      rfl
    rw [hev.deriv_eq,
      deriv_mul (B₁.1.2.differentiableAt (isOpen_ball.mem_nhds z.2))
        (B₂.1.2.differentiableAt (isOpen_ball.mem_nhds z.2)),
      bcfZeroExtend_of_mem _ z.2, bcfZeroExtend_of_mem _ z.2]
  refine ⟨B₁, B₂, isBlaschkeElement_blaschkeSubProd u hz S₁,
    isBlaschkeElement_blaschkeSubProd 1 hz S₁ᶜ, ?_, ?_, ?_, ?_, hmul, ?_, ?_⟩
  · intro w hw
    obtain ⟨⟨k, _⟩, hzk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff u (hz.subtype S₁) w).mp hw
    rw [hzk]; exact hz_real k
  · intro w hw
    obtain ⟨⟨k, _⟩, hzk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype S₁ᶜ) w).mp hw
    rw [hzk]; exact hz_real k
  · intro w hw
    have hd := hsimple w (by rw [hmul]; change B₁.1.1 w * B₂.1.1 w = 0; rw [hw, zero_mul])
    rw [hderiv_mul w, hw, zero_mul, add_zero] at hd
    exact left_ne_zero_of_mul hd
  · intro w hw
    have hd := hsimple w (by rw [hmul]; change B₁.1.1 w * B₂.1.1 w = 0; rw [hw, mul_zero])
    rw [hderiv_mul w, hw, mul_zero, zero_add] at hd
    exact right_ne_zero_of_mul hd
  · intro x hx
    let w : ball (0 : ℂ) 1 := ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩
    change (blaschkeSeqHInfty u (hz.subtype S₁)).1 w = 0 ↔ B.1.1 w = 0 ∧ P x
    rw [hBeq, coe_blaschkeSeqHInfty_eq_zero_iff, coe_blaschkeSeqHInfty_eq_zero_iff]
    constructor
    · rintro ⟨⟨k, hk⟩, hzk⟩
      have hre : (z k).re = x := by simpa [w] using (congrArg Complex.re hzk).symm
      exact ⟨⟨k, hzk⟩, hre ▸ hk⟩
    · rintro ⟨⟨k, hzk⟩, hPx⟩
      have hre : (z k).re = x := by simpa [w] using (congrArg Complex.re hzk).symm
      exact ⟨⟨k, show P (z k).re by rwa [hre]⟩, hzk⟩
  · intro x hx
    let w : ball (0 : ℂ) 1 := ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩
    change (blaschkeSeqHInfty 1 (hz.subtype S₁ᶜ)).1 w = 0 ↔ B.1.1 w = 0 ∧ ¬ P x
    rw [hBeq, coe_blaschkeSeqHInfty_eq_zero_iff, coe_blaschkeSeqHInfty_eq_zero_iff]
    constructor
    · rintro ⟨⟨k, hk⟩, hzk⟩
      have hre : (z k).re = x := by simpa [w] using (congrArg Complex.re hzk).symm
      exact ⟨⟨k, hzk⟩, hre ▸ hk⟩
    · rintro ⟨⟨k, hzk⟩, hPx⟩
      have hre : (z k).re = x := by simpa [w] using (congrArg Complex.re hzk).symm
      exact ⟨⟨k, show ¬ P (z k).re by rwa [hre]⟩, hzk⟩

end SimpleZeroDivisibilityAndPartition

end Complex
