module

public import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Product Decomposition of Minimal Sets and the Flat Torus Theorem

This module proves the product decomposition of minimal sets for hyperbolic isometries and the
Flat Torus Theorem (Bridson–Haefliger II.7.1) for free abelian isometric actions on complete
$\mathrm{CAT}(0)$ metric spaces:

- **Product decomposition of $\mathrm{Min}(g)$**: for a hyperbolic isometry $g$ with axis $\gamma$
  in a $\mathrm{CAT}(0)$ space $X$, $\mathrm{Min}(g)$ splits isometrically as
  `WithLp 2 (hyperbolicMinSlice g γ × ℝ) ≃ᵢ minSet g` with $g$ acting as $(y, t) \mapsto
  (y, t + \tau(g))$, and every isometry commuting with $g$ preserves $\mathrm{Min}(g)$ and splits
  across the product.
- **Flat Torus Theorem (Bridson–Haefliger II.7.1) and normalizer splitting**: for a free abelian
  group $A \simeq \mathbb{Z}^k$ acting metrically properly and semisimply by isometries on a
  complete $\mathrm{CAT}(0)$ space $X$, `Metric.commonMinSet A` is nonempty, closed, geodesically
  convex, and splits isometrically as $Y \times_{\ell^2} \mathbb{R}^k$ so that $A$ acts trivially
  on $Y$ and as a full-rank lattice of translations on $\mathbb{R}^k$; every isometry normalizing
  $A$ preserves `commonMinSet A` and splits across $Y \times \mathbb{R}^k$.

## Main declarations

- `Metric.withLpProdFinZero`, `Metric.withLpProdSnoc`, `Metric.isGeodesicSegment_withLpProd`,
  `Metric.fst_const_of_isometry_withLpProd_bdd`, `Metric.isometryEquiv_withLpProd_split_of_fst_bdd`:
  canonical $\ell^2$-product Euclidean splitting helpers.
- `Metric.hyperbolicMinSlice`, `Metric.hyperbolicMinSetEquiv`,
  `Metric.hyperbolicMinSetEquiv_apply_g`, `Metric.commute_hyperbolicMinSetEquiv`: product
  decomposition of $\mathrm{Min}(g)$ and commuting isometry splitting.
- `Metric.commonMinSet`, `Metric.isClosed_commonMinSet`, `Metric.isGeodesicallyConvex_commonMinSet`,
  `Metric.flatTorus_splitting`, `Metric.flatTorus_normalizer_splitting`: Flat Torus Theorem and
  normalizer splitting.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal BigOperators PaperLib.Metric PaperLib.WithLp

namespace Metric

/-! ### 1. Euclidean $\ell^2$-Product Splitting Helpers -/

/-- Canonical isometry $Y \times_{\ell^2} \mathbb{R}^0 \simeq_i Y$. -/
noncomputable def withLpProdFinZero {Y : Type*} [PseudoMetricSpace Y] :
    WithLp 2 (Y × EuclideanSpace ℝ (Fin 0)) ≃ᵢ Y where
  toFun p := p.fst
  invFun y := WithLp.toLp 2 (y, 0)
  left_inv p := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · rfl
    · ext i; exact Fin.elim0 i
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist p q ^ 2 = dist p.fst q.fst ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq, Subsingleton.elim p.snd q.snd, dist_self,
        zero_pow two_ne_zero,
        add_zero]
    nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p.fst) (y := q.fst)]

@[simp] theorem withLpProdFinZero_apply {Y : Type*} [PseudoMetricSpace Y]
    (p : WithLp 2 (Y × EuclideanSpace ℝ (Fin 0))) : withLpProdFinZero p = p.fst := (rfl)

/-- Canonical isometry $(Y \times_{\ell^2} \mathbb{R}^k) \times_{\ell^2} \mathbb{R} \simeq_i
Y \times_{\ell^2} \mathbb{R}^{k+1}$ via `Fin.snoc`. -/
noncomputable def withLpProdSnoc {Y : Type*} [PseudoMetricSpace Y] (k : ℕ) :
    WithLp 2 (WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) × ℝ) ≃ᵢ
      WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1))) where
  toFun p := WithLp.toLp 2 (p.fst.fst,
    (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (p.fst.snd : Fin k → ℝ) p.snd))
  invFun q := WithLp.toLp 2 (WithLp.toLp 2 (q.fst,
    (EuclideanSpace.equiv (Fin k) ℝ).symm (Fin.init (q.snd : Fin (k + 1) → ℝ))),
    q.snd (Fin.last k))
  left_inv p := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · apply (WithLp.equiv 2 _).injective; apply Prod.ext
      · rfl
      · ext i; simp
    · simp
  right_inv q := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · rfl
    · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (WithLp.toLp 2 (p.fst.fst,
        (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (p.fst.snd : Fin k → ℝ) p.snd)))
        (WithLp.toLp 2 (q.fst.fst,
        (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (q.fst.snd : Fin k → ℝ) q.snd))) ^ 2 =
        dist p q ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq, PaperLib.WithLp.prod_dist_sq_eq,
        PaperLib.WithLp.prod_dist_sq_eq,
        PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
    nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := WithLp.toLp 2 (p.fst.fst,
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (p.fst.snd : Fin k → ℝ) p.snd)))
      (y := WithLp.toLp 2 (q.fst.fst,
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (q.fst.snd : Fin k → ℝ) q.snd)))]

@[simp] theorem withLpProdSnoc_symm_apply {Y : Type*} [PseudoMetricSpace Y] (k : ℕ)
    (y : Y) (u : EuclideanSpace ℝ (Fin (k + 1))) :
    (withLpProdSnoc k).symm (WithLp.toLp 2 (y, u)) =
      WithLp.toLp 2 (WithLp.toLp 2 (y,
        (EuclideanSpace.equiv (Fin k) ℝ).symm (Fin.init u.ofLp)), u.ofLp (Fin.last k)) := (rfl)

private lemma withLpProd_dist_sq_eq {Y E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace E]
    (y₁ y₂ : Y) (u₁ u₂ : E) :
    dist (WithLp.toLp 2 (y₁, u₁)) (WithLp.toLp 2 (y₂, u₂)) ^ 2 =
      dist y₁ y₂ ^ 2 + dist u₁ u₂ ^ 2 := by
  rw [PaperLib.WithLp.prod_dist_sq_eq]; rfl

/-- Explicit minimizing geodesic segment in the $\ell^2$-product $Y \times_{\ell^2} \mathbb{R}^k$
of a $\mathrm{CAT}(0)$ metric space $Y$ with Euclidean space $\mathbb{R}^k$. -/
theorem isGeodesicSegment_withLpProd {Y : Type*} [MetricSpace Y] [TauCeti.IsCATZeroSpace Y]
    {k : ℕ} (y₁ y₂ : Y) (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    TauCeti.IsGeodesicSegment
      (fun θ : ℝ ↦ WithLp.toLp 2 (TauCeti.catZeroGeodesic y₁ y₂ θ, (1 - θ) • u₁ + θ • u₂))
      (WithLp.toLp 2 (y₁, u₁)) (WithLp.toLp 2 (y₂, u₂)) := by
  refine ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩
  have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic y₁ y₂
  have hsq : dist (WithLp.toLp 2 (TauCeti.catZeroGeodesic y₁ y₂ s, (1 - s) • u₁ + s • u₂))
      (WithLp.toLp 2 (TauCeti.catZeroGeodesic y₁ y₂ t, (1 - t) • u₁ + t • u₂)) ^ 2 =
      (|s - t| * dist (WithLp.toLp 2 (y₁, u₁)) (WithLp.toLp 2 (y₂, u₂))) ^ 2 := by
    rw [withLpProd_dist_sq_eq, hseg.dist_eq s hs t ht, mul_pow, mul_pow, withLpProd_dist_sq_eq]
    have hdiff : ((1 - s) • u₁ + s • u₂) - ((1 - t) • u₁ + t • u₂) = (s - t) • (u₂ - u₁) := by
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm u₂ u₁]
    ring
  nlinarith [dist_nonneg (x := WithLp.toLp 2 (TauCeti.catZeroGeodesic y₁ y₂ s,
    (1 - s) • u₁ + s • u₂))
    (y := WithLp.toLp 2 (TauCeti.catZeroGeodesic y₁ y₂ t, (1 - t) • u₁ + t • u₂)),
    mul_nonneg (abs_nonneg (s - t))
      (dist_nonneg (x := WithLp.toLp 2 (y₁, u₁)) (y := WithLp.toLp 2 (y₂, u₂)))]

/-- An isometric embedding of $\mathbb{R}^k$ into $Y \times_{\ell^2} \mathbb{R}^k$ with
bounded first projection has constant first projection. -/
theorem fst_const_of_isometry_withLpProd_bdd {Y : Type*} [MetricSpace Y]
    [TauCeti.IsCATZeroSpace Y] {k : ℕ} {f : EuclideanSpace ℝ (Fin k) → WithLp 2 (Y ×
      EuclideanSpace ℝ (Fin k))} (hf : Isometry f)
    {C : ℝ} (hb : ∀ u : EuclideanSpace ℝ (Fin k), dist (f u).fst (f 0).fst ≤ C)
    (u : EuclideanSpace ℝ (Fin k)) : (f u).fst = (f 0).fst := by
  have hpow (n : ℕ) : dist (f ((2 : ℝ) ^ n • u)).fst (f 0).fst =
      (2 : ℝ) ^ n * dist (f u).fst (f 0).fst := by
    induction n with
    | zero => simp
    | succ n ih =>
      set p := f 0; set m := f ((2 : ℝ) ^ n • u); set q := f ((2 : ℝ) ^ (n + 1) • u)
      have hseg0 : TauCeti.IsGeodesicSegment
          (fun θ : ℝ ↦ (1 - θ) • (0 : EuclideanSpace ℝ (Fin k)) + θ • ((2 : ℝ) ^ (n + 1) • u))
          0 ((2 : ℝ) ^ (n + 1) • u) := by
        refine ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩
        have hdiff : ((1 - s) • (0 : EuclideanSpace ℝ (Fin k)) + s • ((2 : ℝ) ^ (n + 1) • u)) -
            ((1 - t) • 0 + t • ((2 : ℝ) ^ (n + 1) • u)) = (s - t) • ((2 : ℝ) ^ (n + 1) • u) := by
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, dist_zero_left]
      have hseg1 := hseg0.comp_isometry hf
      have hp : WithLp.toLp 2 (p.fst, p.snd) = p := (WithLp.equiv 2 _).injective rfl
      have hq : WithLp.toLp 2 (q.fst, q.snd) = q := (WithLp.equiv 2 _).injective rfl
      have hseg2 : TauCeti.IsGeodesicSegment
          (fun θ : ℝ ↦ WithLp.toLp 2 (TauCeti.catZeroGeodesic p.fst q.fst θ,
            (1 - θ) • p.snd + θ • q.snd)) p q :=
        hp ▸ hq ▸ isGeodesicSegment_withLpProd p.fst q.fst p.snd q.snd
      have hmid := hseg1.eqOn hseg2
        (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      have harg : (1 - (1 / 2 : ℝ)) • (0 : EuclideanSpace ℝ (Fin k)) +
          (1 / 2 : ℝ) • ((2 : ℝ) ^ (n + 1) • u) = (2 : ℝ) ^ n • u := by
        rw [smul_zero, zero_add, smul_smul]; congr 1; ring
      have hmid_fst : m.fst = TauCeti.catZeroGeodesic p.fst q.fst (1 / 2) := by
        have := congrArg (fun z ↦ z.fst) hmid
        change (f ((1 - (1 / 2 : ℝ)) • (0 : EuclideanSpace ℝ (Fin k)) +
          (1 / 2 : ℝ) • ((2 : ℝ) ^ (n + 1) • u))).fst =
            TauCeti.catZeroGeodesic p.fst q.fst (1 / 2) at this
        rw [harg] at this; exact this
      have hhalf := (TauCeti.isGeodesicSegment_catZeroGeodesic p.fst q.fst).dist_source_apply
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      rw [← hmid_fst, dist_comm p.fst m.fst, dist_comm p.fst q.fst] at hhalf
      rw [ih] at hhalf; rw [pow_succ]; linarith
  by_contra hne
  have hpos : 0 < dist (f u).fst (f 0).fst := dist_pos.2 hne
  obtain ⟨n, hn⟩ := exists_nat_gt (C / dist (f u).fst (f 0).fst)
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hgt : C < (2 : ℝ) ^ n * dist (f u).fst (f 0).fst :=
    (div_lt_iff₀ hpos).1 (hn.trans h2n)
  linarith [hpow n, hb ((2 : ℝ) ^ n • u)]

/-- An isometry of $Y \times_{\ell^2} \mathbb{R}^k$ whose forward and inverse first
projections are bounded along each $\mathbb{R}^k$-fiber splits as a product isometry. -/
theorem isometryEquiv_withLpProd_split_of_fst_bdd {Y : Type*} [MetricSpace Y]
    [TauCeti.IsCATZeroSpace Y] [Nonempty Y] {k : ℕ}
    (ψ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)))
    (hbdd : ∀ y : Y, ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin k),
      dist (ψ (WithLp.toLp 2 (y, u))).fst (ψ (WithLp.toLp 2 (y, 0))).fst ≤ C)
    (hbdd_symm : ∀ y : Y, ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin k),
      dist (ψ.symm (WithLp.toLp 2 (y, u))).fst (ψ.symm (WithLp.toLp 2 (y, 0))).fst ≤ C) :
    ∃ (hY : Y ≃ᵢ Y) (hE : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
      ∀ (y : Y) (u : EuclideanSpace ℝ (Fin k)),
        ψ (WithLp.toLp 2 (y, u)) = WithLp.toLp 2 (hY y, hE u) := by
  have hiso_slice (y : Y) : Isometry (fun u : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (y, u)) :=
    Isometry.of_dist_eq fun u₁ u₂ ↦ by
      have hsq : dist (WithLp.toLp 2 (y, u₁)) (WithLp.toLp 2 (y, u₂)) ^ 2 = dist u₁ u₂ ^ 2 := by
        rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
      nlinarith [dist_nonneg (x := WithLp.toLp 2 (y, u₁)) (y := WithLp.toLp 2 (y, u₂)),
        dist_nonneg (x := u₁) (y := u₂)]
  let fY : Y → Y := fun y ↦ (ψ (WithLp.toLp 2 (y, 0))).fst
  let gY : Y → Y := fun y ↦ (ψ.symm (WithLp.toLp 2 (y, 0))).fst
  have hf_eq (y : Y) (u : EuclideanSpace ℝ (Fin k)) : (ψ (WithLp.toLp 2 (y, u))).fst = fY y := by
    obtain ⟨C, hC⟩ := hbdd y
    exact fst_const_of_isometry_withLpProd_bdd (ψ.isometry.comp (hiso_slice y)) hC u
  have hg_eq (y : Y) (u : EuclideanSpace ℝ (Fin k)) :
      (ψ.symm (WithLp.toLp 2 (y, u))).fst = gY y := by
    obtain ⟨C, hC⟩ := hbdd_symm y
    exact fst_const_of_isometry_withLpProd_bdd (ψ.symm.isometry.comp (hiso_slice y)) hC u
  have hgf (y : Y) : gY (fY y) = y := by
    have h1 := hg_eq (fY y) (ψ (WithLp.toLp 2 (y, 0))).snd
    have h2 : WithLp.toLp 2 (fY y, (ψ (WithLp.toLp 2 (y, 0))).snd) = ψ (WithLp.toLp 2 (y, 0)) :=
      (WithLp.equiv 2 _).injective rfl
    rw [h2, ψ.symm_apply_apply] at h1; exact h1.symm
  have hfg (y : Y) : fY (gY y) = y := by
    have h1 := hf_eq (gY y) (ψ.symm (WithLp.toLp 2 (y, 0))).snd
    have h2 : WithLp.toLp 2 (gY y, (ψ.symm (WithLp.toLp 2 (y, 0))).snd) =
        ψ.symm (WithLp.toLp 2 (y, 0)) := (WithLp.equiv 2 _).injective rfl
    rw [h2, ψ.apply_symm_apply] at h1; exact h1.symm
  have hf_le (y₁ y₂ : Y) : dist (fY y₁) (fY y₂) ≤ dist y₁ y₂ := by
    have h1 := ψ.dist_eq (WithLp.toLp 2 (y₁, 0)) (WithLp.toLp 2 (y₂, 0))
    have hL : dist (ψ (WithLp.toLp 2 (y₁, 0))) (ψ (WithLp.toLp 2 (y₂, 0))) ^ 2 =
        dist (fY y₁) (fY y₂) ^ 2 +
          dist (ψ (WithLp.toLp 2 (y₁, 0))).snd (ψ (WithLp.toLp 2 (y₂, 0))).snd ^ 2 :=
      PaperLib.WithLp.prod_dist_sq_eq _ _
    have hR : dist (WithLp.toLp 2 (y₁, (0 : EuclideanSpace ℝ (Fin k))))
        (WithLp.toLp 2 (y₂, 0)) ^ 2 = dist y₁ y₂ ^ 2 := by
      rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
    rw [h1] at hL
    nlinarith [sq_nonneg (dist (ψ (WithLp.toLp 2 (y₁, 0))).snd (ψ (WithLp.toLp 2 (y₂, 0))).snd),
      dist_nonneg (x := fY y₁) (y := fY y₂), dist_nonneg (x := y₁) (y := y₂)]
  have hg_le (y₁ y₂ : Y) : dist (gY y₁) (gY y₂) ≤ dist y₁ y₂ := by
    have h1 := ψ.symm.dist_eq (WithLp.toLp 2 (y₁, 0)) (WithLp.toLp 2 (y₂, 0))
    have hL : dist (ψ.symm (WithLp.toLp 2 (y₁, 0))) (ψ.symm (WithLp.toLp 2 (y₂, 0))) ^ 2 =
        dist (gY y₁) (gY y₂) ^ 2 +
          dist (ψ.symm (WithLp.toLp 2 (y₁, 0))).snd (ψ.symm (WithLp.toLp 2 (y₂, 0))).snd ^ 2 :=
      PaperLib.WithLp.prod_dist_sq_eq _ _
    have hR : dist (WithLp.toLp 2 (y₁, (0 : EuclideanSpace ℝ (Fin k))))
        (WithLp.toLp 2 (y₂, 0)) ^ 2 = dist y₁ y₂ ^ 2 := by
      rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
    rw [h1] at hL
    nlinarith [sq_nonneg (dist (ψ.symm (WithLp.toLp 2 (y₁, 0))).snd
      (ψ.symm (WithLp.toLp 2 (y₂, 0))).snd),
      dist_nonneg (x := gY y₁) (y := gY y₂), dist_nonneg (x := y₁) (y := y₂)]
  have hf_iso : Isometry fY := Isometry.of_dist_eq fun y₁ y₂ ↦
    le_antisymm (hf_le y₁ y₂) (by simpa [hgf] using hg_le (fY y₁) (fY y₂))
  let hY : Y ≃ᵢ Y := ⟨⟨fY, gY, hgf, hfg⟩, hf_iso⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hsnd_eq (y : Y) (u : EuclideanSpace ℝ (Fin k)) :
      (ψ (WithLp.toLp 2 (y, u))).snd = (ψ (WithLp.toLp 2 (y₀, u))).snd := by
    have h1 := ψ.dist_eq (WithLp.toLp 2 (y, u)) (WithLp.toLp 2 (y₀, u))
    have hL : dist (ψ (WithLp.toLp 2 (y, u))) (ψ (WithLp.toLp 2 (y₀, u))) ^ 2 =
        dist (fY y) (fY y₀) ^ 2 +
          dist (ψ (WithLp.toLp 2 (y, u))).snd (ψ (WithLp.toLp 2 (y₀, u))).snd ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq, hf_eq, hf_eq]
    have hR : dist (WithLp.toLp 2 (y, u)) (WithLp.toLp 2 (y₀, u)) ^ 2 = dist y y₀ ^ 2 := by
      rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
    rw [h1, hR, hf_iso.dist_eq] at hL
    have h0 : dist (ψ (WithLp.toLp 2 (y, u))).snd (ψ (WithLp.toLp 2 (y₀, u))).snd = 0 := by
      nlinarith [dist_nonneg (x := (ψ (WithLp.toLp 2 (y, u))).snd)
        (y := (ψ (WithLp.toLp 2 (y₀, u))).snd)]
    exact dist_eq_zero.1 h0
  let hE : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
    { toFun := fun u ↦ (ψ (WithLp.toLp 2 (y₀, u))).snd
      invFun := fun u ↦ (ψ.symm (WithLp.toLp 2 (fY y₀, u))).snd
      left_inv := fun u ↦ by
        have hpair : WithLp.toLp 2 (fY y₀, (ψ (WithLp.toLp 2 (y₀, u))).snd) =
            ψ (WithLp.toLp 2 (y₀, u)) := by
          apply (WithLp.equiv 2 _).injective; apply Prod.ext
          · exact (hf_eq y₀ u).symm
          · rfl
        change (ψ.symm (WithLp.toLp 2 (fY y₀, (ψ (WithLp.toLp 2 (y₀, u))).snd))).snd = u
        rw [hpair, ψ.symm_apply_apply]; rfl
      right_inv := fun u ↦ by
        have hpair : WithLp.toLp 2 (y₀, (ψ.symm (WithLp.toLp 2 (fY y₀, u))).snd) =
            ψ.symm (WithLp.toLp 2 (fY y₀, u)) := by
          apply (WithLp.equiv 2 _).injective; apply Prod.ext
          · change y₀ = (ψ.symm (WithLp.toLp 2 (fY y₀, u))).fst; rw [hg_eq, hgf]
          · rfl
        change (ψ (WithLp.toLp 2 (y₀, (ψ.symm (WithLp.toLp 2 (fY y₀, u))).snd))).snd = u
        rw [hpair, ψ.apply_symm_apply]; rfl
      isometry_toFun := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        have h1 := ψ.dist_eq (WithLp.toLp 2 (y₀, u₁)) (WithLp.toLp 2 (y₀, u₂))
        have hL : dist (ψ (WithLp.toLp 2 (y₀, u₁))) (ψ (WithLp.toLp 2 (y₀, u₂))) ^ 2 =
            dist (ψ (WithLp.toLp 2 (y₀, u₁))).snd (ψ (WithLp.toLp 2 (y₀, u₂))).snd ^ 2 := by
          rw [PaperLib.WithLp.prod_dist_sq_eq, hf_eq, hf_eq, dist_self, zero_pow two_ne_zero,
            zero_add]
        have hR : dist (WithLp.toLp 2 (y₀, u₁)) (WithLp.toLp 2 (y₀, u₂)) ^ 2 = dist u₁ u₂ ^ 2 := by
          rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
        rw [h1, hR] at hL
        nlinarith [dist_nonneg (x := (ψ (WithLp.toLp 2 (y₀, u₁))).snd)
          (y := (ψ (WithLp.toLp 2 (y₀, u₂))).snd), dist_nonneg (x := u₁) (y := u₂)] }
  refine ⟨hY, hE, fun y u ↦ ?_⟩
  apply (WithLp.equiv 2 _).injective; apply Prod.ext
  · exact hf_eq y u
  · exact hsnd_eq y u

/-! ### 1. Product Decomposition of `Min(g)` for Hyperbolic Isometries -/

section HyperbolicSplitting

variable {X : Type*} [MetricSpace X]

/-- Any two axes of a hyperbolic isometry $g$ are parallel. -/
theorem IsAxis.areParallelLines {g : X ≃ᵢ X} {γ₁ γ₂ : ℝ → X}
    (hpos : 0 < translationLength g) (h₁ : IsAxis g γ₁) (h₂ : IsAxis g γ₂) :
    AreParallelLines γ₁ γ₂ := by
  set τ := translationLength g
  refine areParallelLines_iff.2 ⟨(isAxis_iff.1 h₁).1, (isAxis_iff.1 h₂).1,
    dist (γ₁ 0) (γ₂ 0) + 2 * τ, fun t ↦ ?_⟩
  set k := ⌊t / τ⌋; set s := t - (k : ℝ) * τ
  have hs0 : 0 ≤ s := sub_nonneg.2 ((le_div_iff₀ hpos).1 (Int.floor_le (t / τ)))
  have hsτ : s ≤ τ := by
    have := (div_le_iff₀ hpos).1 (Int.lt_floor_add_one (t / τ)).le; linarith
  have h1 : γ₁ t = (g ^ k) (γ₁ s) := by rw [h₁.zpow, sub_add_cancel]
  have h2 : γ₂ t = (g ^ k) (γ₂ s) := by rw [h₂.zpow, sub_add_cancel]
  rw [h1, h2, (g ^ k).dist_eq]
  have htri := dist_triangle4 (γ₁ s) (γ₁ 0) (γ₂ 0) (γ₂ s)
  have hd1 : dist (γ₁ s) (γ₁ 0) = s := by
    rw [isIsometricLine_iff.1 (isAxis_iff.1 h₁).1, sub_zero, abs_of_nonneg hs0]
  have hd2 : dist (γ₂ 0) (γ₂ s) = s := by
    rw [isIsometricLine_iff.1 (isAxis_iff.1 h₂).1, zero_sub, abs_neg, abs_of_nonneg hs0]
  linarith

/-- For a hyperbolic isometry $g$ with axis $\gamma$, $\mathrm{Min}(g) \subseteq P(\gamma)$. -/
theorem minSet_subset_parallelSet_of_isAxis [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    {γ : ℝ → X} (hpos : 0 < translationLength g) (hγ : IsAxis g γ) :
    minSet g ⊆ parallelSet γ := by
  intro x hx
  obtain ⟨γx, hγx, hγx0⟩ := exists_isAxis_of_mem_minSet hpos hx
  exact mem_parallelSet_iff.2 ⟨γx, hγ.areParallelLines hpos hγx, 0, hγx0⟩

/-- The cross-section $Y_g = \{ x \in \mathrm{Min}(g) \mid b_\gamma^+(x) = 0 \}$ of the minimal
set of a hyperbolic isometry $g$ along an axis $\gamma$. -/
def hyperbolicMinSlice (g : X ≃ᵢ X) (γ : ℝ → X) : Set X :=
  {x : X | x ∈ minSet g ∧ busemannPos γ x = 0}

theorem hyperbolicMinSlice_def (g : X ≃ᵢ X) (γ : ℝ → X) :
    hyperbolicMinSlice g γ = {x : X | x ∈ minSet g ∧ busemannPos γ x = 0} := (rfl)

@[simp, grind =] theorem mem_hyperbolicMinSlice_iff {g : X ≃ᵢ X} {γ : ℝ → X} {x : X} :
    x ∈ hyperbolicMinSlice g γ ↔ x ∈ minSet g ∧ busemannPos γ x = 0 := Iff.rfl

/-- `hyperbolicMinSlice g γ` is nonempty whenever $\gamma$ is an axis of $g$. -/
theorem nonempty_hyperbolicMinSlice {g : X ≃ᵢ X} {γ : ℝ → X} (hγ : IsAxis g γ) :
    (hyperbolicMinSlice g γ).Nonempty :=
  ⟨γ 0, hγ.mem_minSet 0, by rw [busemannPos_apply_line (isAxis_iff.1 hγ).1 0, neg_zero]⟩

/-- `hyperbolicMinSlice g γ` is closed whenever $\gamma$ is an isometric line. -/
theorem isClosed_hyperbolicMinSlice {g : X ≃ᵢ X} {γ : ℝ → X} (hγ : IsIsometricLine γ) :
    IsClosed (hyperbolicMinSlice g γ) := by
  have heq : hyperbolicMinSlice g γ = minSet g ∩ {z : X | busemannRay γ z = 0} := by
    ext z; simp only [mem_hyperbolicMinSlice_iff, mem_inter_iff, mem_ofPred_eq, busemannPos_def]
  rw [heq]
  exact (isClosed_minSet g).inter
    (isClosed_eq (continuous_busemannRay hγ.isIsometricRay) continuous_const)

/-- `hyperbolicMinSlice g γ` is geodesically convex in a $\mathrm{CAT}(0)$ metric space. -/
theorem isGeodesicallyConvex_hyperbolicMinSlice [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    {γ : ℝ → X} (hpos : 0 < translationLength g) (hγ : IsAxis g γ) :
    IsGeodesicallyConvex (hyperbolicMinSlice g γ) := by
  have heq : hyperbolicMinSlice g γ = minSet g ∩ parallelSlice γ := by
    ext z; simp only [mem_hyperbolicMinSlice_iff, mem_inter_iff, mem_parallelSlice_iff]
    exact ⟨fun ⟨hm, hb⟩ ↦ ⟨hm, minSet_subset_parallelSet_of_isAxis hpos hγ hm, hb⟩,
      fun ⟨hm, _, hb⟩ ↦ ⟨hm, hb⟩⟩
  rw [heq]
  exact (isGeodesicallyConvex_minSet g).inter
    (isGeodesicallyConvex_parallelSlice (isAxis_iff.1 hγ).1)

private def toParallelSlice [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} {γ : ℝ → X}
    (hpos : 0 < translationLength g) (hγ : IsAxis g γ) (y : hyperbolicMinSlice g γ) :
    parallelSlice γ :=
  ⟨y.1, mem_parallelSlice_iff.2
    ⟨minSet_subset_parallelSet_of_isAxis hpos hγ (mem_hyperbolicMinSlice_iff.1 y.2).1,
     (mem_hyperbolicMinSlice_iff.1 y.2).2⟩⟩

/-- **Product Decomposition of $\mathrm{Min}(g)$** (Bridson–Haefliger II.6.8(4)): for a hyperbolic
isometry $g$ with axis $\gamma$ in a $\mathrm{CAT}(0)$ metric space,
`WithLp 2 (hyperbolicMinSlice g γ × ℝ) ≃ᵢ minSet g`. -/
noncomputable def hyperbolicMinSetEquiv [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} {γ : ℝ → X}
    (hpos : 0 < translationLength g) (hγ : IsAxis g γ) :
    WithLp 2 (hyperbolicMinSlice g γ × ℝ) ≃ᵢ minSet g where
  toFun p :=
    let y := toParallelSlice hpos hγ p.fst
    ⟨(parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (y, p.snd)) : X), by
      obtain ⟨γx, hγx, hγx0⟩ :=
        exists_isAxis_of_mem_minSet hpos (mem_hyperbolicMinSlice_iff.1 p.fst.2).1
      have hpar := hγ.areParallelLines hpos hγx
      have heq := eq_parallelSplittingEquiv_of_areParallelLines hpar y 0
        (by rw [parallelSplittingEquiv_zero]; exact hγx0) p.snd
      rw [zero_add] at heq; rw [← heq]; exact hγx.mem_minSet p.snd⟩
  invFun x :=
    let px := (parallelSplittingEquiv (γ := γ)).symm
      ⟨x.1, minSet_subset_parallelSet_of_isAxis hpos hγ x.2⟩
    WithLp.toLp 2 (⟨px.fst.1, by
      obtain ⟨γx, hγx, hγx0⟩ := exists_isAxis_of_mem_minSet hpos x.2
      have hpar := hγ.areParallelLines hpos hγx
      have hpx_eq : (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (px.fst, px.snd)) : X) =
          x.1 := by
        have h : WithLp.toLp 2 (px.fst, px.snd) = px := (WithLp.equiv 2 _).injective rfl
        rw [h]; exact congrArg Subtype.val ((parallelSplittingEquiv (γ := γ)).apply_symm_apply _)
      have heq := eq_parallelSplittingEquiv_of_areParallelLines hpar px.fst px.snd
        (hγx0.trans hpx_eq.symm) (-px.snd)
      rw [add_neg_cancel, parallelSplittingEquiv_zero] at heq
      exact ⟨heq ▸ hγx.mem_minSet (-px.snd), (mem_parallelSlice_iff.1 px.fst.2).2⟩⟩, px.snd)
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    let y := toParallelSlice hpos hγ p.fst
    have hsymm := (parallelSplittingEquiv (γ := γ)).symm_apply_apply (WithLp.toLp 2 (y, p.snd))
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun q ↦ (q.fst : X)) hsymm)
    · exact congrArg (fun q ↦ q.snd) hsymm
  right_inv x := Subtype.ext <| by
    let px := (parallelSplittingEquiv (γ := γ)).symm
      ⟨x.1, minSet_subset_parallelSet_of_isAxis hpos hγ x.2⟩
    have hpair : WithLp.toLp 2 (px.fst, px.snd) = px := (WithLp.equiv 2 _).injective rfl
    exact (congrArg (fun q ↦ (parallelSplittingEquiv (γ := γ) q : X)) hpair).trans
      (congrArg Subtype.val ((parallelSplittingEquiv (γ := γ)).apply_symm_apply _))
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    let yp := toParallelSlice hpos hγ p.fst
    let yq := toParallelSlice hpos hγ q.fst
    have h1 := (parallelSplittingEquiv (γ := γ)).dist_eq
      (WithLp.toLp 2 (yp, p.snd)) (WithLp.toLp 2 (yq, q.snd))
    have hsq : dist (WithLp.toLp 2 (yp, p.snd)) (WithLp.toLp 2 (yq, q.snd)) ^ 2 = dist p q ^ 2 := by
      rw [PaperLib.WithLp.prod_dist_sq_eq, PaperLib.WithLp.prod_dist_sq_eq]; rfl
    have h2 : dist (WithLp.toLp 2 (yp, p.snd)) (WithLp.toLp 2 (yq, q.snd)) = dist p q := by
      nlinarith [dist_nonneg (x := WithLp.toLp 2 (yp, p.snd)) (y := WithLp.toLp 2 (yq, q.snd)),
        dist_nonneg (x := p) (y := q)]
    exact (Subtype.dist_eq _ _).symm.trans (h1.trans h2)

private lemma hyperbolicMinSetEquiv_val [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} {γ : ℝ → X}
    (hpos : 0 < translationLength g) (hγ : IsAxis g γ) (y : hyperbolicMinSlice g γ) (t : ℝ) :
    (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (y, t)) : X) =
      (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (toParallelSlice hpos hγ y, t)) : X) := rfl

/-- On the zero section $(y, 0)$, `hyperbolicMinSetEquiv` embeds `hyperbolicMinSlice g γ`
identically. -/
@[simp, grind =] theorem hyperbolicMinSetEquiv_zero [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X}
    {γ : ℝ → X} (hpos : 0 < translationLength g) (hγ : IsAxis g γ) (y : hyperbolicMinSlice g γ) :
    (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (y, (0 : ℝ))) : X) = y.1 :=
  parallelSplittingEquiv_zero (toParallelSlice hpos hγ y)

/-- Under `hyperbolicMinSetEquiv`, the hyperbolic isometry $g$ acts by translation by $\tau(g)$
on the $\mathbb{R}$-factor and trivially on `hyperbolicMinSlice g γ`. -/
theorem hyperbolicMinSetEquiv_apply_g [TauCeti.IsCATZeroSpace X] {g : X ≃ᵢ X} {γ : ℝ → X}
    (hpos : 0 < translationLength g) (hγ : IsAxis g γ) (y : hyperbolicMinSlice g γ) (t : ℝ) :
    g (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (y, t)) : X) =
      (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (y, t + translationLength g)) : X) := by
  let yp := toParallelSlice hpos hγ y
  obtain ⟨γy, hγy, hγy0⟩ := exists_isAxis_of_mem_minSet hpos (mem_hyperbolicMinSlice_iff.1 y.2).1
  have hpar := hγ.areParallelLines hpos hγy
  have heq (u : ℝ) : γy u = (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (yp, u)) : X) := by
    simpa [zero_add] using eq_parallelSplittingEquiv_of_areParallelLines hpar yp 0
      (by rw [parallelSplittingEquiv_zero]; exact hγy0) u
  rw [hyperbolicMinSetEquiv_val, hyperbolicMinSetEquiv_val, ← heq t,
    ← heq (t + translationLength g)]
  exact (isAxis_iff.1 hγy).2 t

/-- Every isometry $h$ commuting with a hyperbolic isometry $g$ preserves $\mathrm{Min}(g)$ and
splits across `hyperbolicMinSetEquiv hpos hγ` as $(h_Y, t \mapsto t + c)$. -/
theorem commute_hyperbolicMinSetEquiv [TauCeti.IsCATZeroSpace X] {g h : X ≃ᵢ X} {γ : ℝ → X}
    (hpos : 0 < translationLength g) (hγ : IsAxis g γ) (hcomm : h * g = g * h) :
    ∃ (hY : hyperbolicMinSlice g γ ≃ᵢ hyperbolicMinSlice g γ) (c : ℝ),
      ∀ (y : hyperbolicMinSlice g γ) (t : ℝ),
        h (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (y, t)) : X) =
          (hyperbolicMinSetEquiv hpos hγ (WithLp.toLp 2 (hY y, t + c)) : X) := by
  set Φ := hyperbolicMinSetEquiv hpos hγ
  have hmem (k : X ≃ᵢ X) (hk : k * g = g * k) {x : X} (hx : x ∈ minSet g) : k x ∈ minSet g := by
    rw [← minSet_image_of_commute hk]; exact ⟨x, hx, rfl⟩
  have hcomm_inv : h⁻¹ * g = g * h⁻¹ := by
    calc h⁻¹ * g = h⁻¹ * (g * h) * h⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      _ = h⁻¹ * (h * g) * h⁻¹ := by rw [hcomm]
      _ = g * h⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hfiber (k : X ≃ᵢ X) (hk : k * g = g * k) (y : hyperbolicMinSlice g γ) :
      ∃ (y' : hyperbolicMinSlice g γ) (c : ℝ), ∀ t : ℝ,
        k (Φ (WithLp.toLp 2 (y, t)) : X) = (Φ (WithLp.toLp 2 (y', t + c)) : X) := by
    set p0 := Φ.symm ⟨k (Φ (WithLp.toLp 2 (y, 0)) : X), hmem k hk (Φ (WithLp.toLp 2 (y, 0))).2⟩
    refine ⟨p0.fst, p0.snd, fun t ↦ ?_⟩
    let ℓ : ℝ → X := fun s ↦ k (Φ (WithLp.toLp 2 (y, s)) : X)
    have hℓ_axis : IsAxis g ℓ := by
      refine isAxis_iff.2 ⟨isIsometricLine_iff.2 fun s₁ s₂ ↦ ?_, fun s ↦ ?_⟩
      · rw [k.dist_eq, ← Subtype.dist_eq, Φ.dist_eq]
        have hsq : dist (WithLp.toLp 2 (y, s₁)) (WithLp.toLp 2 (y, s₂)) ^ 2 = |s₁ - s₂| ^ 2 := by
          rw [withLpProd_dist_sq_eq]; simp [Real.dist_eq]
        nlinarith [dist_nonneg (x := WithLp.toLp 2 (y, s₁)) (y := WithLp.toLp 2 (y, s₂)),
          abs_nonneg (s₁ - s₂)]
      · have hkg : g (k (Φ (WithLp.toLp 2 (y, s)) : X)) =
            k (g (Φ (WithLp.toLp 2 (y, s)) : X)) := by
          have := congrArg (fun f : X ≃ᵢ X ↦ f (Φ (WithLp.toLp 2 (y, s)) : X)) hk.symm
          simpa using this
        rw [hkg, hyperbolicMinSetEquiv_apply_g hpos hγ y s]
    let yp' := toParallelSlice hpos hγ p0.fst
    have h0 : ℓ 0 = (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 (yp', p0.snd)) : X) := by
      have hp0_eq : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := (WithLp.equiv 2 _).injective rfl
      have hΦp0 : (Φ (WithLp.toLp 2 (p0.fst, p0.snd)) : X) = k (Φ (WithLp.toLp 2 (y, 0)) : X) := by
        rw [hp0_eq]; exact congrArg Subtype.val (Φ.apply_symm_apply _)
      exact hΦp0.symm
    have heq := eq_parallelSplittingEquiv_of_areParallelLines
      (hγ.areParallelLines hpos hℓ_axis) yp' p0.snd h0 t
    rw [hyperbolicMinSetEquiv_val, add_comm t p0.snd]; exact heq
  choose fY cf hcf using hfiber h hcomm
  choose gY cg hcg using hfiber h⁻¹ hcomm_inv
  obtain ⟨y₀, hy₀⟩ := nonempty_hyperbolicMinSlice hγ
  let y0 : hyperbolicMinSlice g γ := ⟨y₀, hy₀⟩
  have hcf_const (y : hyperbolicMinSlice g γ) : cf y = cf y0 := by
    have hdist (t : ℝ) : dist (fY y) (fY y0) ^ 2 + (cf y - (t + cf y0)) ^ 2 =
        dist y y0 ^ 2 + t ^ 2 := by
      have h1 := h.dist_eq (Φ (WithLp.toLp 2 (y, 0)) : X) (Φ (WithLp.toLp 2 (y0, t)) : X)
      rw [hcf y 0, hcf y0 t, zero_add] at h1
      have hL : dist (Φ (WithLp.toLp 2 (fY y, cf y)) : X)
          (Φ (WithLp.toLp 2 (fY y0, t + cf y0)) : X) ^ 2 =
          dist (fY y) (fY y0) ^ 2 + (cf y - (t + cf y0)) ^ 2 := by
        rw [← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq, Real.dist_eq, sq_abs]
      have hR : dist (Φ (WithLp.toLp 2 (y, 0)) : X) (Φ (WithLp.toLp 2 (y0, t)) : X) ^ 2 =
          dist y y0 ^ 2 + t ^ 2 := by
        rw [← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq, Real.dist_eq, zero_sub,
          abs_neg, sq_abs]
      rw [h1] at hL; linarith
    linarith [hdist 1, hdist (-1)]
  have hf_iso : Isometry fY := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    have h1 := h.dist_eq (Φ (WithLp.toLp 2 (y₁, 0)) : X) (Φ (WithLp.toLp 2 (y₂, 0)) : X)
    rw [hcf y₁ 0, hcf y₂ 0, zero_add, zero_add, hcf_const y₁, hcf_const y₂] at h1
    have hL : dist (Φ (WithLp.toLp 2 (fY y₁, cf y0)) : X)
        (Φ (WithLp.toLp 2 (fY y₂, cf y0)) : X) ^ 2 = dist (fY y₁) (fY y₂) ^ 2 := by
      rw [← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq]; simp
    have hR : dist (Φ (WithLp.toLp 2 (y₁, 0)) : X) (Φ (WithLp.toLp 2 (y₂, 0)) : X) ^ 2 =
        dist y₁ y₂ ^ 2 := by
      rw [← Subtype.dist_eq, Φ.dist_eq, withLpProd_dist_sq_eq]; simp
    rw [h1] at hL
    nlinarith [dist_nonneg (x := fY y₁) (y := fY y₂), dist_nonneg (x := y₁) (y := y₂)]
  have hgf (y : hyperbolicMinSlice g γ) : gY (fY y) = y := by
    have h1 := hcg (fY y) (cf y)
    have h2 : (h⁻¹ (h (Φ (WithLp.toLp 2 (y, 0)) : X))) = (Φ (WithLp.toLp 2 (y, 0)) : X) :=
      h.symm_apply_apply _
    rw [← zero_add (cf y), ← hcf y 0, h2, zero_add] at h1
    have h3 : WithLp.toLp 2 (y, (0 : ℝ)) = WithLp.toLp 2 (gY (fY y), cf y + cg (fY y)) :=
      Φ.injective (Subtype.ext h1)
    exact (congrArg (fun p ↦ p.fst) h3).symm
  have hfg (y : hyperbolicMinSlice g γ) : fY (gY y) = y := by
    have h1 := hcf (gY y) (cg y)
    have h2 : h (h⁻¹ (Φ (WithLp.toLp 2 (y, 0)) : X)) = (Φ (WithLp.toLp 2 (y, 0)) : X) :=
      h.apply_symm_apply _
    rw [← zero_add (cg y), ← hcg y 0, h2, zero_add] at h1
    have h3 : WithLp.toLp 2 (y, (0 : ℝ)) = WithLp.toLp 2 (fY (gY y), cg y + cf (gY y)) :=
      Φ.injective (Subtype.ext h1)
    exact (congrArg (fun p ↦ p.fst) h3).symm
  exact ⟨⟨⟨fY, gY, hgf, hfg⟩, hf_iso⟩, cf y0, fun y t ↦ by rw [← hcf_const y]; exact hcf y t⟩

end HyperbolicSplitting

/-! ### 2. Flat Torus Theorem (Bridson–Haefliger II.7.1) and Commensurator Splitting -/

section FlatTorus

variable {X : Type*} [MetricSpace X]

/-- The **common minimal set** $\mathrm{Min}(A) = \bigcap_{a \in A} \mathrm{Min}(a)$ of a subgroup
$A \le \mathrm{Isom}(X)$. -/
def commonMinSet (A : Subgroup (X ≃ᵢ X)) : Set X := ⋂ a ∈ A, minSet a

theorem commonMinSet_def (A : Subgroup (X ≃ᵢ X)) : commonMinSet A = ⋂ a ∈ A, minSet a := (rfl)

@[simp, grind =] theorem mem_commonMinSet_iff {A : Subgroup (X ≃ᵢ X)} {x : X} :
    x ∈ commonMinSet A ↔ ∀ a ∈ A, x ∈ minSet a := by simp [commonMinSet_def]

/-- `commonMinSet A` is closed in every metric space. -/
theorem isClosed_commonMinSet (A : Subgroup (X ≃ᵢ X)) : IsClosed (commonMinSet A) := by
  rw [commonMinSet_def]; exact isClosed_biInter fun a _ ↦ isClosed_minSet a

/-- `commonMinSet A` is geodesically convex in every $\mathrm{CAT}(0)$ metric space. -/
theorem isGeodesicallyConvex_commonMinSet [TauCeti.IsCATZeroSpace X] (A : Subgroup (X ≃ᵢ X)) :
    IsGeodesicallyConvex (commonMinSet A) := by
  rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rw [mem_commonMinSet_iff]; intro a ha
  exact isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_minSet a) hγ
    (mem_commonMinSet_iff.1 hx a ha) (mem_commonMinSet_iff.1 hy a ha) t ht

/-- Any isometry normalizing $A$ preserves `commonMinSet A`. -/
theorem image_commonMinSet_of_normalizes {A : Subgroup (X ≃ᵢ X)} {h : X ≃ᵢ X}
    (hnorm : ∀ a ∈ A, h * a * h⁻¹ ∈ A ∧ h⁻¹ * a * h ∈ A) :
    h '' commonMinSet A = commonMinSet A := by
  ext y; simp only [mem_image, mem_commonMinSet_iff]; constructor
  · rintro ⟨x, hx, rfl⟩ a ha
    have hx' := hx (h⁻¹ * a * h) (hnorm a ha).2
    have himg : h x ∈ h '' minSet (h⁻¹ * a * h) := ⟨x, hx', rfl⟩
    rw [← minSet_conj h (h⁻¹ * a * h)] at himg
    simpa [mul_assoc] using himg
  · intro hy; refine ⟨h⁻¹ y, fun a ha ↦ ?_, h.apply_symm_apply y⟩
    have hy' := hy (h * a * h⁻¹) (hnorm a ha).1
    rw [minSet_conj h a] at hy'
    obtain ⟨z, hz, hzy⟩ := hy'
    have : h⁻¹ y = z := by rw [← hzy]; exact h.symm_apply_apply z
    rwa [this]

/-- Any $\mathbb{R}$-linearly independent $k$-tuple in $\mathbb{R}^k$ generates a cocompact
$\mathbb{Z}$-lattice. -/
theorem linearIndependent_basis_cocompact {k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin k)} (hli : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin k),
      ∃ z : Fin k → ℤ, dist (∑ i : Fin k, (z i : ℝ) • v i) u ≤ C := by
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by simp
  let b : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  refine ⟨∑ i : Fin k, ‖v i‖, Finset.sum_nonneg fun i _ ↦ norm_nonneg _, fun u ↦ ?_⟩
  let z : Fin k → ℤ := fun i ↦ ⌊b.repr u i⌋
  refine ⟨z, ?_⟩
  have hu : u = ∑ i : Fin k, b.repr u i • v i := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank'] using (b.sum_repr u).symm
  rw [dist_eq_norm]; conv_lhs => rw [hu]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h1 : |(z i : ℝ) - b.repr u i| ≤ 1 := by
    have hfl := Int.floor_le (b.repr u i); have hlt := Int.lt_floor_add_one (b.repr u i)
    rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Decomposition of a homomorphism on a free abelian group of rank $k$ over its basis. -/
theorem hom_sum_eq_w {k : ℕ} {A : Type*} [Group A]
    (e : A ≃* Multiplicative (Fin k → ℤ)) (w : A →* Multiplicative (EuclideanSpace ℝ (Fin k)))
    (z : Fin k → ℤ) :
    Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd z))) =
      ∑ i : Fin k, (z i : ℝ) •
        Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd (Pi.single i 1)))) := by
  have hz : z = ∑ i : Fin k, z i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hprod : Multiplicative.ofAdd z =
      ∏ i : Fin k, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (z i) := by
    conv_lhs => rw [hz]
    rw [ofAdd_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [ofAdd_zsmul]
  let f : Multiplicative (Fin k → ℤ) →* Multiplicative (EuclideanSpace ℝ (Fin k)) :=
    w.comp e.symm.toMonoidHom
  change Multiplicative.toAdd (f (Multiplicative.ofAdd z)) = _
  rw [hprod, map_prod f, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zpow f, toAdd_zpow, ← Int.cast_smul_eq_zsmul ℝ]; rfl

/-- **Flat Torus Theorem** (Bridson–Haefliger II.7.1): if a free abelian subgroup
$A \simeq \mathbb{Z}^k$ of $\mathrm{Isom}(X)$ acts metrically properly and semisimply on a
nonempty complete $\mathrm{CAT}(0)$ metric space $X$, then $\mathrm{Min}(A)$ is nonempty, closed,
geodesically convex, and splits isometrically as $Y \times_{\ell^2} \mathbb{R}^k$ for a nonempty
closed geodesically convex slice $Y \subseteq \mathrm{Min}(A)$ such that $A$ acts trivially on $Y$
and by a full-rank lattice of translations on $\mathbb{R}^k$. -/
theorem flatTorus_splitting :
    ∀ {k : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [Nonempty X]
      {A : Subgroup (X ≃ᵢ X)} (e : A ≃* Multiplicative (Fin k → ℤ))
      (_hprop : IsMetricProperAction A) (_hsemi : ∀ a ∈ A, IsSemisimple a),
      ∃ (Y : Set X), Y ⊆ commonMinSet A ∧ Y.Nonempty ∧ IsClosed Y ∧ IsGeodesicallyConvex Y ∧
        ∃ (Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ commonMinSet A)
          (w : A →* Multiplicative (EuclideanSpace ℝ (Fin k))),
          LinearIndependent ℝ (fun i : Fin k ↦
            Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd (Pi.single i 1))))) ∧
          ∀ (a : A) (y : Y) (u : EuclideanSpace ℝ (Fin k)),
            a.1 (Φ (WithLp.toLp 2 (y, u)) : X) =
              (Φ (WithLp.toLp 2 (y, u + Multiplicative.toAdd (w a))) : X) := by
  intro k
  induction k with
  | zero =>
    intro X _ _ _ hne A e _ _
    have hA_triv : ∀ a : A, a = 1 := fun a ↦ e.injective (Subsingleton.elim _ _)
    have hmin : commonMinSet A = univ := by
      ext x; simp only [mem_commonMinSet_iff, mem_univ, iff_true]; intro a ha
      have ha1 : a = 1 := congrArg Subtype.val (hA_triv ⟨a, ha⟩)
      rw [ha1, minSet_one]; trivial
    let eU : X ≃ᵢ commonMinSet A :=
      { toFun := fun x ↦ ⟨x, by rw [hmin]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let eY : (univ : Set X) ≃ᵢ X :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    refine ⟨univ, by rw [hmin], univ_nonempty, isClosed_univ, isGeodesicallyConvex_univ,
      (withLpProdFinZero.trans eY).trans eU, 1, linearIndependent_empty_type, fun a y u ↦ ?_⟩
    have ha1 : a.1 = 1 := congrArg Subtype.val (hA_triv a)
    simp [ha1, eU, eY, withLpProdFinZero]
  | succ k ih =>
    intro X _ _ _ hne A e hprop hsemi
    let g₀ : A := e.symm (Multiplicative.ofAdd (Pi.single (Fin.last k) 1))
    have hg₀_hyp : IsHyperbolic g₀.1 := by
      rcases (hsemi g₀.1 g₀.2).isElliptic_or_isHyperbolic with hell | hhyp
      · obtain ⟨x₀, hx₀⟩ := isElliptic_iff.1 hell
        exfalso
        have hfix (n : ℤ) : (g₀ ^ n).1 x₀ = x₀ := by
          have hpow : (g₀ ^ n).1 = g₀.1 ^ n := by simp
          rw [hpow]
          have hnat (m : ℕ) : (g₀.1 ^ m) x₀ = x₀ := by
            induction m with
            | zero => simp
            | succ m ihm => rw [pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ihm, hx₀]
          cases n with
          | ofNat m => exact hnat m
          | negSucc m =>
            rw [zpow_negSucc]; apply (g₀.1 ^ (m + 1)).injective
            change (g₀.1 ^ (m + 1)) ((g₀.1 ^ (m + 1)).symm x₀) = _
            rw [(g₀.1 ^ (m + 1)).apply_symm_apply, hnat (m + 1)]
        have hinj : Function.Injective (fun n : ℤ ↦ (g₀ ^ n).1) := fun m n hmn ↦ by
          have h1 : g₀ ^ m = g₀ ^ n := Subtype.ext hmn
          have h2 := congrArg (fun a ↦ Multiplicative.toAdd (e a) (Fin.last k)) h1
          simpa [g₀] using h2
        have hsub : range (fun n : ℤ ↦ (g₀ ^ n).1) ⊆
            {a : X ≃ᵢ X | a ∈ A ∧ dist x₀ (a x₀) ≤ 0} := by
          rintro _ ⟨n, rfl⟩; exact ⟨(g₀ ^ n).2, by rw [hfix n, dist_self]⟩
        exact Set.infinite_range_of_injective hinj
          ((isMetricProperAction_iff.1 hprop x₀ 0).subset hsub)
      · exact hhyp
    have hg₀_semi : (minSet g₀.1).Nonempty := isSemisimple_iff.1 (isHyperbolic_iff.1 hg₀_hyp).1
    have hg₀_pos : 0 < translationLength g₀.1 := (isHyperbolic_iff.1 hg₀_hyp).2
    obtain ⟨x₀, hx₀⟩ := hg₀_semi
    obtain ⟨γ₀, hγ₀, -⟩ := exists_isAxis_of_mem_minSet hg₀_pos hx₀
    set τ₀ := translationLength g₀.1
    set Y₀ := hyperbolicMinSlice g₀.1 γ₀
    set Ψ₀ := hyperbolicMinSetEquiv hg₀_pos hγ₀
    have hY₀_ne : Nonempty Y₀ := (nonempty_hyperbolicMinSlice hγ₀).to_subtype
    have hY₀_closed : IsClosed Y₀ := isClosed_hyperbolicMinSlice (isAxis_iff.1 hγ₀).1
    have hY₀_comp : CompleteSpace Y₀ := hY₀_closed.isComplete.completeSpace_coe
    have hY₀_conv : IsGeodesicallyConvex Y₀ :=
      isGeodesicallyConvex_hyperbolicMinSlice hg₀_pos hγ₀
    have hY₀_cat0 : TauCeti.IsCATZeroSpace Y₀ :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY₀_conv
    have hA_comm (a b : A) : a.1 * b.1 = b.1 * a.1 := by
      have : a * b = b * a := e.injective (by rw [map_mul, map_mul, mul_comm])
      exact congrArg Subtype.val this
    have hsplit_all (a : A) := commute_hyperbolicMinSetEquiv hg₀_pos hγ₀ (hA_comm a g₀)
    choose ρ_fun c_fun hρc using hsplit_all
    have hρc_uniq {a : A} {f : Y₀ ≃ᵢ Y₀} {c : ℝ}
        (h : ∀ y t, a.1 (Ψ₀ (WithLp.toLp 2 (y, t)) : X) = (Ψ₀ (WithLp.toLp 2 (f y, t + c)) : X)) :
        f = ρ_fun a ∧ c = c_fun a := by
      obtain ⟨y⟩ := hY₀_ne
      have h0 : ∀ y' : Y₀, f y' = ρ_fun a y' ∧ c = c_fun a := fun y' ↦ by
        have heq := (h y' 0).symm.trans (hρc a y' 0)
        have hpair := Ψ₀.injective (Subtype.ext heq)
        exact ⟨congrArg (fun p ↦ p.fst) hpair, by simpa using congrArg (fun p ↦ p.snd) hpair⟩
      exact ⟨IsometryEquiv.ext fun y' ↦ (h0 y').1, (h0 y).2⟩
    let ρ : A →* (Y₀ ≃ᵢ Y₀) :=
      { toFun := ρ_fun
        map_one' := (hρc_uniq (a := 1) (f := 1) (c := 0) (fun y t ↦ by simp)).1.symm
        map_mul' := fun a b ↦ (hρc_uniq (a := a * b) (f := ρ_fun a * ρ_fun b)
          (c := c_fun a + c_fun b) (fun y t ↦ by
            change a.1 (b.1 (Ψ₀ (WithLp.toLp 2 (y, t)) : X)) = _
            rw [hρc b y t, hρc a (ρ_fun b y) (t + c_fun b), add_assoc,
              add_comm (c_fun b) (c_fun a)]; rfl)).1.symm }
    let cHom : A →* Multiplicative ℝ :=
      { toFun := fun a ↦ Multiplicative.ofAdd (c_fun a)
        map_one' := by
          have h1 := (hρc_uniq (a := 1) (f := 1) (c := 0) (fun y t ↦ by simp)).2.symm
          change Multiplicative.ofAdd (c_fun 1) = Multiplicative.ofAdd 0; rw [h1]
        map_mul' := fun a b ↦ by
          have hm := (hρc_uniq (a := a * b) (f := ρ_fun a * ρ_fun b) (c := c_fun a + c_fun b)
            (fun y t ↦ by
              change a.1 (b.1 (Ψ₀ (WithLp.toLp 2 (y, t)) : X)) = _
              rw [hρc b y t, hρc a (ρ_fun b y) (t + c_fun b), add_assoc,
                add_comm (c_fun b) (c_fun a)]; rfl)).2.symm
          change Multiplicative.ofAdd (c_fun (a * b)) = Multiplicative.ofAdd (c_fun a + c_fun b)
          rw [hm] }
    have hρg₀ : ρ g₀ = 1 :=
      (hρc_uniq (a := g₀) (f := 1) (c := τ₀)
        (fun y t ↦ hyperbolicMinSetEquiv_apply_g hg₀_pos hγ₀ y t)).1.symm
    have hcg₀ : c_fun g₀ = τ₀ :=
      (hρc_uniq (a := g₀) (f := 1) (c := τ₀)
        (fun y t ↦ hyperbolicMinSetEquiv_apply_g hg₀_pos hγ₀ y t)).2.symm
    let emb : Multiplicative (Fin k → ℤ) →* A :=
      { toFun := fun z ↦ e.symm (Multiplicative.ofAdd (Fin.snoc (α := fun _ ↦ ℤ)
          (Multiplicative.toAdd z) 0))
        map_one' := by
          change e.symm (Multiplicative.ofAdd (Fin.snoc (α := fun _ ↦ ℤ) 0 0)) = 1
          have : Fin.snoc (α := fun _ ↦ ℤ) (0 : Fin k → ℤ) (0 : ℤ) = 0 := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          rw [this]; exact e.symm.map_one
        map_mul' := fun z₁ z₂ ↦ by
          change e.symm (Multiplicative.ofAdd (Fin.snoc (α := fun _ ↦ ℤ)
            (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) 0)) = _
          have : Fin.snoc (α := fun _ ↦ ℤ) (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) 0 =
              Fin.snoc (α := fun _ ↦ ℤ) (Multiplicative.toAdd z₁) 0 +
                Fin.snoc (α := fun _ ↦ ℤ) (Multiplicative.toAdd z₂) 0 := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          rw [this, ofAdd_add, map_mul] }
    let φ : Multiplicative (Fin k → ℤ) →* (Y₀ ≃ᵢ Y₀) := ρ.comp emb
    have hfin_pre (y : Y₀) (r : ℝ) :
        {z : Multiplicative (Fin k → ℤ) | dist y (φ z y) ≤ r}.Finite := by
      let shift : Multiplicative (Fin k → ℤ) → X ≃ᵢ X :=
        fun z ↦ (emb z * g₀ ^ (-⌊c_fun (emb z) / τ₀⌋)).1
      have hshift_inj : Function.Injective shift := fun z₁ z₂ h12 ↦ by
        have heq : emb z₁ * g₀ ^ (-⌊c_fun (emb z₁) / τ₀⌋) =
            emb z₂ * g₀ ^ (-⌊c_fun (emb z₂) / τ₀⌋) := Subtype.ext h12
        have h2 := congrArg e heq
        simp only [map_mul, map_zpow, emb, g₀, MulEquiv.apply_symm_apply] at h2
        apply Multiplicative.toAdd.injective; ext j
        have hj := congrFun (congrArg Multiplicative.toAdd h2) j.castSucc
        simpa [Fin.snoc_castSucc] using hj
      have hsub : {z : Multiplicative (Fin k → ℤ) | dist y (φ z y) ≤ r} ⊆
          shift ⁻¹' {a : X ≃ᵢ X | a ∈ A ∧ dist (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)
            (a (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)) ≤ Real.sqrt (max 0 r ^ 2 + τ₀ ^ 2)} := by
        intro z hz; refine ⟨(emb z * g₀ ^ (-⌊c_fun (emb z) / τ₀⌋)).2, ?_⟩
        set m := -⌊c_fun (emb z) / τ₀⌋
        have hρb : ρ (emb z * g₀ ^ m) = φ z := by simp [φ, map_mul, map_zpow, hρg₀]
        have hcb : c_fun (emb z * g₀ ^ m) = c_fun (emb z) + (m : ℝ) * τ₀ := by
          have h1 := congrArg Multiplicative.toAdd (cHom.map_mul (emb z) (g₀ ^ m))
          rw [map_zpow cHom g₀ m, toAdd_mul, toAdd_zpow, zsmul_eq_mul] at h1
          simpa [cHom, hcg₀] using h1
        have hact := hρc (emb z * g₀ ^ m) y 0
        have hsq : dist (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)
            ((emb z * g₀ ^ m).1 (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)) ^ 2 =
            dist y (φ z y) ^ 2 + (c_fun (emb z) + (m : ℝ) * τ₀) ^ 2 := by
          rw [hact, zero_add, ← Subtype.dist_eq, Ψ₀.dist_eq, withLpProd_dist_sq_eq,
            show ρ_fun (emb z * g₀ ^ m) = φ z from hρb, hcb, Real.dist_eq, zero_sub, abs_neg,
            sq_abs]
        have hbd_c : |c_fun (emb z) + (m : ℝ) * τ₀| ≤ τ₀ := by
          have h1 : (⌊c_fun (emb z) / τ₀⌋ : ℝ) * τ₀ ≤ c_fun (emb z) :=
            (le_div_iff₀ hg₀_pos).1 (Int.floor_le (c_fun (emb z) / τ₀))
          have h2 : c_fun (emb z) < ((⌊c_fun (emb z) / τ₀⌋ : ℝ) + 1) * τ₀ :=
            (div_lt_iff₀ hg₀_pos).1 (Int.lt_floor_add_one (c_fun (emb z) / τ₀))
          rw [abs_le]; constructor <;> push_cast [m] <;> linarith
        have hbd_sq : dist (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)
            ((emb z * g₀ ^ m).1 (Ψ₀ (WithLp.toLp 2 (y, 0)) : X)) ^ 2 ≤
            max 0 r ^ 2 + τ₀ ^ 2 := by
          rw [hsq]
          have h1 : dist y (φ z y) ^ 2 ≤ max 0 r ^ 2 := by
            have := hz.trans (le_max_right 0 r)
            nlinarith [dist_nonneg (x := y) (y := φ z y), le_max_left (0 : ℝ) r]
          have h2 : (c_fun (emb z) + (m : ℝ) * τ₀) ^ 2 ≤ τ₀ ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (c_fun (emb z) + (m : ℝ) * τ₀), hg₀_pos.le]
          linarith
        exact Real.le_sqrt_of_sq_le hbd_sq
      exact (((isMetricProperAction_iff.1 hprop) (Ψ₀ (WithLp.toLp 2 (y, 0)) : X) _).preimage
        (hshift_inj.injOn)).subset hsub
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro z hz
      obtain ⟨y⟩ := hY₀_ne
      by_contra hz1
      have hinj_z : Function.Injective (fun n : ℤ ↦ z ^ n) := fun m n hmn ↦ by
        by_contra hne
        have hmn' : z ^ m = z ^ n := hmn
        have h0 : z ^ (m - n) = 1 := by rw [zpow_sub, hmn', mul_inv_cancel]
        apply hz1; apply Multiplicative.toAdd.injective; ext j
        have hj := congrFun (congrArg Multiplicative.toAdd h0) j
        simp only [toAdd_zpow, toAdd_one, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply,
          mul_eq_zero] at hj
        exact hj.resolve_left (sub_ne_zero.2 hne)
      exact (Set.infinite_range_of_injective hinj_z) ((hfin_pre y 0).subset (by
        rintro _ ⟨n, rfl⟩; simp [map_zpow, MonoidHom.mem_ker.1 hz]))
    let A' : Subgroup (Y₀ ≃ᵢ Y₀) := φ.range
    let e' : A' ≃* Multiplicative (Fin k → ℤ) := (MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b hab ↦ hφ_inj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩).symm
    have hA'_prop : IsMetricProperAction A' := isMetricProperAction_iff.2 fun y r ↦ by
      have himg : {f : Y₀ ≃ᵢ Y₀ | f ∈ A' ∧ dist y (f y) ≤ r} =
          φ '' {z : Multiplicative (Fin k → ℤ) | dist y (φ z y) ≤ r} := by
        ext f; simp only [mem_ofPred_eq, mem_image, A', MonoidHom.mem_range]
        exact ⟨fun ⟨⟨z, hz⟩, hd⟩ ↦ ⟨z, hz ▸ hd, hz⟩, fun ⟨z, hd, hz⟩ ↦ ⟨⟨z, hz⟩, hz ▸ hd⟩⟩
      rw [himg]; exact (hfin_pre y r).image φ
    have hmin_equiv (a : A) :
        IsSemisimple (ρ a) ∧ ∀ (y : Y₀) (t : ℝ),
          (Ψ₀ (WithLp.toLp 2 (y, t)) : X) ∈ minSet a.1 ↔ y ∈ minSet (ρ a) := by
      have hmin_g_inv (h : X ≃ᵢ X) (hk : h * g₀.1 = g₀.1 * h) :
          ∀ x ∈ minSet g₀.1, h x ∈ minSet g₀.1 := fun x hx ↦ by
        rw [← minSet_image_of_commute hk]; exact ⟨x, hx, rfl⟩
      have ha_inv_comm : a.1⁻¹ * g₀.1 = g₀.1 * a.1⁻¹ := by simpa using hA_comm a⁻¹ g₀
      obtain ⟨xm, hxm_g, hxm_a⟩ := exists_mem_inter_minSet_of_isGeodesicallyConvex
        ⟨x₀, hx₀⟩ (isClosed_minSet g₀.1).isComplete (isGeodesicallyConvex_minSet g₀.1)
        (hsemi a.1 a.2) (hmin_g_inv a.1 (hA_comm a g₀)) (hmin_g_inv a.1⁻¹ ha_inv_comm)
      set pm := Ψ₀.symm ⟨xm, hxm_g⟩
      have hdist_a (y : Y₀) (t : ℝ) :
          dist (Ψ₀ (WithLp.toLp 2 (y, t)) : X) (a.1 (Ψ₀ (WithLp.toLp 2 (y, t)) : X)) ^ 2 =
            dist y (ρ a y) ^ 2 + c_fun a ^ 2 := by
        rw [hρc a y t, ← Subtype.dist_eq, Ψ₀.dist_eq, withLpProd_dist_sq_eq, Real.dist_eq,
          show t - (t + c_fun a) = -c_fun a by ring, abs_neg, sq_abs]; rfl
      have hpm_eq : (Ψ₀ (WithLp.toLp 2 (pm.fst, pm.snd)) : X) = xm := by
        have h : WithLp.toLp 2 (pm.fst, pm.snd) = pm := (WithLp.equiv 2 _).injective rfl
        rw [h]; exact congrArg Subtype.val (Ψ₀.apply_symm_apply _)
      have hmin_pm : ∀ y' : Y₀, dist pm.fst (ρ a pm.fst) ≤ dist y' (ρ a y') := fun y' ↦ by
        have h1 : dist xm (a.1 xm) ≤
            dist (Ψ₀ (WithLp.toLp 2 (y', 0)) : X) (a.1 (Ψ₀ (WithLp.toLp 2 (y', 0)) : X)) := by
          rw [mem_minSet_iff.1 hxm_a]; exact translationLength_le_dist a.1 _
        have hsq1 : dist xm (a.1 xm) ^ 2 = dist pm.fst (ρ a pm.fst) ^ 2 + c_fun a ^ 2 := by
          rw [← hpm_eq]; exact hdist_a pm.fst pm.snd
        have hsq2 : dist (Ψ₀ (WithLp.toLp 2 (y', 0)) : X)
            (a.1 (Ψ₀ (WithLp.toLp 2 (y', 0)) : X)) ^ 2 = dist y' (ρ a y') ^ 2 + c_fun a ^ 2 :=
          hdist_a y' 0
        have hsq_le : dist pm.fst (ρ a pm.fst) ^ 2 ≤ dist y' (ρ a y') ^ 2 := by
          nlinarith [dist_nonneg (x := xm) (y := a.1 xm),
            dist_nonneg (x := (Ψ₀ (WithLp.toLp 2 (y', 0)) : X))
              (y := a.1 (Ψ₀ (WithLp.toLp 2 (y', 0)) : X))]
        nlinarith [dist_nonneg (x := pm.fst) (y := ρ a pm.fst),
          dist_nonneg (x := y') (y := ρ a y')]
      have hτ_eq : translationLength (ρ a) = dist pm.fst (ρ a pm.fst) :=
        le_antisymm (translationLength_le_dist (ρ a) pm.fst) (le_translationLength hmin_pm)
      have hτ_sq : translationLength a.1 ^ 2 = translationLength (ρ a) ^ 2 + c_fun a ^ 2 := by
        rw [← mem_minSet_iff.1 hxm_a, hτ_eq, ← hpm_eq]; exact hdist_a pm.fst pm.snd
      refine ⟨isSemisimple_iff.2 ⟨pm.fst, mem_minSet_iff.2 hτ_eq.symm⟩, fun y t ↦ ?_⟩
      simp only [mem_minSet_iff]; constructor
      · intro h; have hsq := hdist_a y t; rw [h, hτ_sq] at hsq
        nlinarith [dist_nonneg (x := y) (y := ρ a y), translationLength_nonneg (ρ a)]
      · intro h; have hsq := hdist_a y t; rw [h, ← hτ_sq] at hsq
        nlinarith [dist_nonneg (x := (Ψ₀ (WithLp.toLp 2 (y, t)) : X))
          (y := a.1 (Ψ₀ (WithLp.toLp 2 (y, t)) : X)), translationLength_nonneg a.1]
    have hA'_semi : ∀ f ∈ A', IsSemisimple f := by rintro _ ⟨z, rfl⟩; exact (hmin_equiv (emb z)).1
    obtain ⟨Y₁, hY₁_sub, hY₁_ne, hY₁_closed, hY₁_conv, Φ₁, w₁, hli₁, hact₁⟩ :=
      ih e' hA'_prop hA'_semi
    have hρ_mem (a : A) : ρ a ∈ A' := by
      set z : Fin (k + 1) → ℤ := Multiplicative.toAdd (e a)
      refine ⟨Multiplicative.ofAdd (Fin.init z), ?_⟩
      have ha_decomp : a = emb (Multiplicative.ofAdd (Fin.init z)) * g₀ ^ (z (Fin.last k)) := by
        apply e.injective; apply Multiplicative.toAdd.injective; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [emb, g₀, z, Fin.snoc_last]
        · simp [emb, g₀, z, Fin.snoc_castSucc, Fin.init]
      conv_rhs => rw [ha_decomp]
      simp [φ, map_mul, map_zpow, hρg₀]
    let Y : Set X := Subtype.val '' Y₁
    have hY_ne : Y.Nonempty := hY₁_ne.image _
    have hY_closed : IsClosed Y :=
      IsClosed.isClosedEmbedding_subtypeVal hY₀_closed |>.isClosedMap _ hY₁_closed
    have hY_conv : IsGeodesicallyConvex Y := by
      rw [isGeodesicallyConvex_iff]; rintro σ x₁ x₂ hσ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ θ hθ
      have hmem0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : σ t ∈ Y₀ :=
        isGeodesicallyConvex_iff.1 hY₀_conv hσ y₁.2 y₂.2 t ht
      let σ₀ : ℝ → Y₀ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨σ t, hmem0 t ht⟩ else y₁
      have hσ₀ : TauCeti.IsGeodesicSegment σ₀ y₁ y₂ := by
        refine ⟨Subtype.ext (by simp [σ₀, hσ.source]), Subtype.ext (by simp [σ₀, hσ.target]),
          fun s hs t ht ↦ ?_⟩
        simp only [σ₀, hs, ht, ↓reduceDIte, Subtype.dist_eq]; exact hσ.dist_eq s hs t ht
      exact ⟨σ₀ θ, isGeodesicallyConvex_iff.1 hY₁_conv hσ₀ hy₁ hy₂ θ hθ, by
        simp only [σ₀, hθ, ↓reduceDIte]⟩
    have hY_sub : Y ⊆ commonMinSet A := by
      rintro _ ⟨y₁, hy₁, rfl⟩; rw [mem_commonMinSet_iff]; intro a ha
      have hy1_min : y₁ ∈ minSet (ρ ⟨a, ha⟩) :=
        mem_commonMinSet_iff.1 (hY₁_sub hy₁) (ρ ⟨a, ha⟩) (hρ_mem ⟨a, ha⟩)
      have h0 := (hmin_equiv ⟨a, ha⟩).2 y₁ 0 |>.2 hy1_min
      rwa [hyperbolicMinSetEquiv_zero] at h0
    let eY₁ : Y ≃ᵢ Y₁ :=
      { toFun := fun y ↦ ⟨⟨y.1, by obtain ⟨y', _, hy'⟩ := y.2; exact hy' ▸ y'.2⟩, by
          obtain ⟨y', hy', hy'eq⟩ := y.2
          have : (⟨y.1, hy'eq ▸ y'.2⟩ : Y₀) = y' := Subtype.ext hy'eq.symm
          rwa [this]⟩
        invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let w : A →* Multiplicative (EuclideanSpace ℝ (Fin (k + 1))) :=
      { toFun := fun a ↦ Multiplicative.ofAdd <| (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm <|
          Fin.snoc (α := fun _ ↦ ℝ) (Multiplicative.toAdd (w₁ ⟨ρ a, hρ_mem a⟩)).ofLp (c_fun a)
        map_one' := by
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
          congr 1; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have h1 := (hρc_uniq (a := 1) (f := 1) (c := 0) (fun y t ↦ by simp)).2.symm
            simp [Fin.snoc_last, h1]
          · have h1 : (⟨ρ 1, hρ_mem 1⟩ : A') = 1 := Subtype.ext (map_one ρ)
            change Fin.snoc (α := fun _ ↦ ℝ)
              (Multiplicative.toAdd (w₁ ⟨ρ 1, hρ_mem 1⟩)).ofLp (c_fun 1) j.castSucc = 0
            rw [Fin.snoc_castSucc, h1]; simp
        map_mul' := fun a b ↦ by
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
          congr 1; ext i
          have hm1 : (⟨ρ (a * b), hρ_mem (a * b)⟩ : A') =
              ⟨ρ a, hρ_mem a⟩ * ⟨ρ b, hρ_mem b⟩ := Subtype.ext (map_mul ρ a b)
          have hmc : c_fun (a * b) = c_fun a + c_fun b := by
            simpa [cHom] using congrArg Multiplicative.toAdd (cHom.map_mul a b)
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.snoc_last, hmc]
          · change Fin.snoc (α := fun _ ↦ ℝ)
              (Multiplicative.toAdd (w₁ ⟨ρ (a * b), hρ_mem (a * b)⟩)).ofLp _ j.castSucc =
              Fin.snoc (α := fun _ ↦ ℝ) _ _ j.castSucc + Fin.snoc (α := fun _ ↦ ℝ) _ _ j.castSucc
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hm1, map_mul, toAdd_mul]
            rfl }
    let mapOut : WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1))) → X := fun p ↦
      let q := (withLpProdSnoc k).symm p
      (Ψ₀ (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2 (eY₁ q.fst.fst, q.fst.snd)) : Y₀), q.snd)) : X)
    have hmapOut_iso : Isometry mapOut := Isometry.of_dist_eq fun p₁ p₂ ↦ by
      set q₁ := (withLpProdSnoc k).symm p₁; set q₂ := (withLpProdSnoc k).symm p₂
      have h1 : dist (mapOut p₁) (mapOut p₂) = dist q₁ q₂ := by
        have hsq : dist (mapOut p₁) (mapOut p₂) ^ 2 = dist q₁ q₂ ^ 2 := by
          change dist (Ψ₀ (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2 (eY₁ q₁.fst.fst, q₁.fst.snd)) : Y₀),
            q₁.snd)) : X) (Ψ₀ (WithLp.toLp 2
            ((Φ₁ (WithLp.toLp 2 (eY₁ q₂.fst.fst, q₂.fst.snd)) : Y₀), q₂.snd)) : X) ^ 2 = _
          rw [← Subtype.dist_eq, Ψ₀.dist_eq, withLpProd_dist_sq_eq, ← Subtype.dist_eq, Φ₁.dist_eq,
            withLpProd_dist_sq_eq, eY₁.dist_eq, PaperLib.WithLp.prod_dist_sq_eq,
              PaperLib.WithLp.prod_dist_sq_eq]
        nlinarith [dist_nonneg (x := mapOut p₁) (y := mapOut p₂), dist_nonneg (x := q₁) (y := q₂)]
      exact h1.trans ((withLpProdSnoc k).symm.dist_eq p₁ p₂)
    have hmapOut_act (a : A) (y : Y) (u : EuclideanSpace ℝ (Fin (k + 1))) :
        a.1 (mapOut (WithLp.toLp 2 (y, u))) =
          mapOut (WithLp.toLp 2 (y, u + Multiplicative.toAdd (w a))) := by
      simp only [mapOut, withLpProdSnoc_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [hρc a _ _]
      change (Ψ₀ (WithLp.toLp 2 (ρ a (Φ₁ (WithLp.toLp 2 (eY₁ y, _)) : Y₀), _)) : X) = _
      rw [hact₁ ⟨ρ a, hρ_mem a⟩ (eY₁ y) _]
      refine congrArg (fun p ↦ (Ψ₀ p : X)) ?_
      apply (WithLp.equiv 2 _).injective; apply Prod.ext
      · refine congrArg (fun q ↦ (Φ₁ q : Y₀)) ?_
        apply (WithLp.equiv 2 _).injective; apply Prod.ext
        · rfl
        · ext j; simp [w, Fin.init, Fin.snoc_castSucc]
      · simp [w, Fin.snoc_last]
    have hrange_eq : range mapOut = commonMinSet A := by
      ext x; constructor
      · rintro ⟨p, rfl⟩; rw [mem_commonMinSet_iff]; intro a ha
        have hC_ne : (range mapOut).Nonempty := ⟨mapOut p, p, rfl⟩
        have hC_comp : IsComplete (range mapOut) := by
          have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
          have : CompleteSpace (WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1)))) :=
            Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
              have hfst : CauchySeq (fun n ↦ (s n).fst) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
                obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
                exact ⟨N, fun m hm n hn ↦ (WithLp.dist_fst_le (s m) (s n)).trans_lt (hN m hm n hn)⟩
              have hsnd : CauchySeq (fun n ↦ (s n).snd) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
                obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
                exact ⟨N, fun m hm n hn ↦ (WithLp.dist_snd_le (s m) (s n)).trans_lt (hN m hm n hn)⟩
              obtain ⟨yf, hyf⟩ := cauchySeq_tendsto_of_complete hfst
              obtain ⟨ys, hys⟩ := cauchySeq_tendsto_of_complete hsnd
              refine ⟨WithLp.toLp 2 (yf, ys), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
              obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hyf (ε / 2) (by positivity)
              obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hys (ε / 2) (by positivity)
              refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
              have hd1 := hN₁ n (le_trans (le_max_left _ _) hn)
              have hd2 := hN₂ n (le_trans (le_max_right _ _) hn)
              have hsq : dist (s n) (WithLp.toLp 2 (yf, ys)) ^ 2 =
                  dist (s n).fst yf ^ 2 + dist (s n).snd ys ^ 2 :=
                    PaperLib.WithLp.prod_dist_sq_eq _ _
              nlinarith [dist_nonneg (x := s n) (y := WithLp.toLp 2 (yf, ys)),
                dist_nonneg (x := (s n).fst) (y := yf), dist_nonneg (x := (s n).snd) (y := ys)]
          exact hmapOut_iso.isUniformInducing.isComplete_range
        have hC_conv : IsGeodesicallyConvex (range mapOut) := by
          rw [isGeodesicallyConvex_iff]; rintro σ _ _ hσ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ θ hθ
          have : TauCeti.IsCATZeroSpace Y :=
            PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
          have hseg := (isGeodesicSegment_withLpProd p₁.fst p₂.fst p₁.snd p₂.snd).comp_isometry
            hmapOut_iso
          have hp₁ : WithLp.toLp 2 (p₁.fst, p₁.snd) = p₁ := (WithLp.equiv 2 _).injective rfl
          have hp₂ : WithLp.toLp 2 (p₂.fst, p₂.snd) = p₂ := (WithLp.equiv 2 _).injective rfl
          rw [hp₁, hp₂] at hseg; rw [hσ.eqOn hseg hθ]; exact ⟨_, rfl⟩
        have hC_inv (b : A) : ∀ z ∈ range mapOut, b.1 z ∈ range mapOut := by
          rintro _ ⟨q, rfl⟩
          have hq : WithLp.toLp 2 (q.fst, q.snd) = q := (WithLp.equiv 2 _).injective rfl
          rw [← hq, hmapOut_act b q.fst q.snd]; exact ⟨_, rfl⟩
        obtain ⟨_, ⟨p₀, rfl⟩, hp₀_min⟩ := exists_mem_inter_minSet_of_isGeodesicallyConvex
          hC_ne hC_comp hC_conv (hsemi a ha) (hC_inv ⟨a, ha⟩) (hC_inv ⟨a, ha⟩⁻¹)
        have hconst_dist (q : WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1)))) :
            dist (mapOut q) (a (mapOut q)) = ‖Multiplicative.toAdd (w ⟨a, ha⟩)‖ := by
          have hq : WithLp.toLp 2 (q.fst, q.snd) = q := (WithLp.equiv 2 _).injective rfl
          conv_lhs => rw [← hq, hmapOut_act ⟨a, ha⟩ q.fst q.snd]
          rw [hmapOut_iso.dist_eq]
          have hsq : dist (WithLp.toLp 2 (q.fst, q.snd))
              (WithLp.toLp 2 (q.fst, q.snd + Multiplicative.toAdd (w ⟨a, ha⟩))) ^ 2 =
              ‖Multiplicative.toAdd (w ⟨a, ha⟩)‖ ^ 2 := by
            rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add, dist_eq_norm,
              sub_add_cancel_left, norm_neg]
          nlinarith [dist_nonneg (x := WithLp.toLp 2 (q.fst, q.snd))
            (y := WithLp.toLp 2 (q.fst, q.snd + Multiplicative.toAdd (w ⟨a, ha⟩))),
            norm_nonneg (Multiplicative.toAdd (w ⟨a, ha⟩))]
        rw [mem_minSet_iff, hconst_dist p, ← hconst_dist p₀]; exact mem_minSet_iff.1 hp₀_min
      · intro hx
        set p₀ := Ψ₀.symm ⟨x, mem_commonMinSet_iff.1 hx g₀.1 g₀.2⟩
        have hp₀_min : p₀.fst ∈ commonMinSet A' := by
          rw [mem_commonMinSet_iff]; rintro _ ⟨z, rfl⟩
          have hpx : (Ψ₀ (WithLp.toLp 2 (p₀.fst, p₀.snd)) : X) = x := by
            have h : WithLp.toLp 2 (p₀.fst, p₀.snd) = p₀ := (WithLp.equiv 2 _).injective rfl
            rw [h]; exact congrArg Subtype.val (Ψ₀.apply_symm_apply _)
          exact (hmin_equiv (emb z)).2 p₀.fst p₀.snd |>.1
            (hpx.symm ▸ mem_commonMinSet_iff.1 hx (emb z).1 (emb z).2)
        set q₁ := Φ₁.symm ⟨p₀.fst, hp₀_min⟩
        refine ⟨withLpProdSnoc k (WithLp.toLp 2 (WithLp.toLp 2 (eY₁.symm q₁.fst, q₁.snd), p₀.snd)),
          ?_⟩
        simp only [mapOut, IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd,
          IsometryEquiv.apply_symm_apply]
        have hq₁ : WithLp.toLp 2 (q₁.fst, q₁.snd) = q₁ := (WithLp.equiv 2 _).injective rfl
        rw [hq₁, Φ₁.apply_symm_apply]
        have hp₀ : WithLp.toLp 2 (p₀.fst, p₀.snd) = p₀ := (WithLp.equiv 2 _).injective rfl
        rw [hp₀]; exact congrArg Subtype.val (Ψ₀.apply_symm_apply _)
    let Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1))) ≃ᵢ commonMinSet A :=
      { toFun := fun p ↦ ⟨mapOut p, hrange_eq ▸ ⟨p, rfl⟩⟩
        invFun := fun x ↦ (hrange_eq.symm ▸ x.2 : x.1 ∈ range mapOut).choose
        left_inv := fun p ↦ hmapOut_iso.injective
          (hrange_eq.symm ▸ (hrange_eq ▸ ⟨p, rfl⟩) : mapOut p ∈ range mapOut).choose_spec
        right_inv := fun x ↦ Subtype.ext
          (hrange_eq.symm ▸ x.2 : x.1 ∈ range mapOut).choose_spec
        isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ hmapOut_iso.dist_eq p₁ p₂ }
    have hli : LinearIndependent ℝ (fun i : Fin (k + 1) ↦
        Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd (Pi.single i 1))))) := by
      rw [Fintype.linearIndependent_iff]; intro f hf
      have hinit_zero : ∑ j : Fin k, f j.castSucc •
          Multiplicative.toAdd (w₁ (e'.symm (Multiplicative.ofAdd (Pi.single j 1)))) = 0 := by
        apply (EuclideanSpace.equiv (Fin k) ℝ).injective; ext m
        have hm := congrFun (congrArg (EuclideanSpace.equiv (Fin (k + 1)) ℝ) hf) m.castSucc
        simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hm ⊢
        rw [Fin.sum_univ_castSucc] at hm
        have hlast_m : (EuclideanSpace.equiv (Fin (k + 1)) ℝ) (Multiplicative.toAdd
            (w (e.symm (Multiplicative.ofAdd (Pi.single (Fin.last k) 1))))) m.castSucc = 0 := by
          have h1 : (⟨ρ g₀, hρ_mem g₀⟩ : A') = 1 := Subtype.ext hρg₀
          change Fin.snoc (α := fun _ ↦ ℝ)
            (Multiplicative.toAdd (w₁ ⟨ρ g₀, hρ_mem g₀⟩)).ofLp (c_fun g₀) m.castSucc = 0
          rw [Fin.snoc_castSucc, h1]; simp
        have hcast_m (j : Fin k) :
            (EuclideanSpace.equiv (Fin (k + 1)) ℝ) (Multiplicative.toAdd
              (w (e.symm (Multiplicative.ofAdd (Pi.single j.castSucc 1))))) m.castSucc =
            (EuclideanSpace.equiv (Fin k) ℝ) (Multiplicative.toAdd
              (w₁ (e'.symm (Multiplicative.ofAdd (Pi.single j 1))))) m := by
          have heq_a : e.symm (Multiplicative.ofAdd (Pi.single j.castSucc 1)) =
              emb (Multiplicative.ofAdd (Pi.single j 1)) := by
            apply e.injective; apply Multiplicative.toAdd.injective; ext i
            refine Fin.lastCases ?_ (fun r ↦ ?_) i
            · simp [emb, Fin.snoc_last]
            · simp [emb, Fin.snoc_castSucc, Pi.single_apply]
          have h1 : (⟨ρ (e.symm (Multiplicative.ofAdd (Pi.single j.castSucc 1))),
              hρ_mem _⟩ : A') = e'.symm (Multiplicative.ofAdd (Pi.single j 1)) := by
            rw [heq_a]; rfl
          change Fin.snoc (α := fun _ ↦ ℝ)
            (Multiplicative.toAdd (w₁ ⟨ρ _, hρ_mem _⟩)).ofLp _ m.castSucc = _
          rw [Fin.snoc_castSucc, h1]; rfl
        simp_rw [hcast_m, hlast_m, mul_zero, add_zero] at hm
        exact hm
      have hcast_zero : ∀ j : Fin k, f j.castSucc = 0 :=
        Fintype.linearIndependent_iff.1 hli₁ _ hinit_zero
      have hlast_zero : f (Fin.last k) = 0 := by
        have hm := congrFun (congrArg (EuclideanSpace.equiv (Fin (k + 1)) ℝ) hf) (Fin.last k)
        simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hm
        rw [Fin.sum_univ_castSucc] at hm
        simp_rw [hcast_zero, zero_mul, Finset.sum_const_zero, zero_add] at hm
        have hτ : (EuclideanSpace.equiv (Fin (k + 1)) ℝ) (Multiplicative.toAdd
            (w (e.symm (Multiplicative.ofAdd (Pi.single (Fin.last k) 1))))) (Fin.last k) = τ₀ := by
          change Fin.snoc (α := fun _ ↦ ℝ) _ (c_fun g₀) (Fin.last k) = τ₀
          rw [Fin.snoc_last, hcg₀]
        rw [hτ] at hm; exact (mul_eq_zero.1 hm).resolve_right hg₀_pos.ne'
      intro i; exact Fin.lastCases hlast_zero hcast_zero i
    exact ⟨Y, hY_sub, hY_ne, hY_closed, hY_conv, Φ, w, hli, hmapOut_act⟩

/-- **Normalizer Splitting in the Flat Torus Theorem**: given a Flat Torus splitting
`Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ commonMinSet A` with full-rank lattice
translations `w`, every isometry $h$ normalizing $A$ preserves $\mathrm{Min}(A)$ and splits as
`(hY, hE)` across `Y × EuclideanSpace ℝ (Fin k)`. -/
theorem flatTorus_normalizer_splitting [TauCeti.IsCATZeroSpace X] {k : ℕ}
    {A : Subgroup (X ≃ᵢ X)} (e : A ≃* Multiplicative (Fin k → ℤ))
    {Y : Set X} (hY_ne : Y.Nonempty) (hY_conv : IsGeodesicallyConvex Y)
    (Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ commonMinSet A)
    (w : A →* Multiplicative (EuclideanSpace ℝ (Fin k)))
    (hli : LinearIndependent ℝ (fun i : Fin k ↦
      Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd (Pi.single i 1))))))
    (hact : ∀ (a : A) (y : Y) (u : EuclideanSpace ℝ (Fin k)),
      a.1 (Φ (WithLp.toLp 2 (y, u)) : X) =
        (Φ (WithLp.toLp 2 (y, u + Multiplicative.toAdd (w a))) : X))
    {h : X ≃ᵢ X} (hnorm : ∀ a ∈ A, h * a * h⁻¹ ∈ A ∧ h⁻¹ * a * h ∈ A) :
    ∃ (hY : Y ≃ᵢ Y) (hE : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
      ∀ (y : Y) (u : EuclideanSpace ℝ (Fin k)),
        h (Φ (WithLp.toLp 2 (y, u)) : X) = (Φ (WithLp.toLp 2 (hY y, hE u)) : X) := by
  have : Nonempty Y := hY_ne.to_subtype
  have : TauCeti.IsCATZeroSpace Y :=
    PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
  have hmem (g : X ≃ᵢ X) (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A ∧ g⁻¹ * a * g ∈ A) {x : X}
      (hx : x ∈ commonMinSet A) : g x ∈ commonMinSet A := by
    rw [← image_commonMinSet_of_normalizes hg]; exact ⟨x, hx, rfl⟩
  have hnorm_inv : ∀ a ∈ A, h⁻¹ * a * h⁻¹⁻¹ ∈ A ∧ h⁻¹⁻¹ * a * h⁻¹ ∈ A := fun a ha ↦ by
    simpa using (hnorm a ha).symm
  let hMin : commonMinSet A ≃ᵢ commonMinSet A :=
    { toFun := fun x ↦ ⟨h x.1, hmem h hnorm x.2⟩
      invFun := fun x ↦ ⟨h⁻¹ x.1, hmem h⁻¹ hnorm_inv x.2⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (h.apply_symm_apply x.1)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ h.dist_eq x.1 y.1 }
  let ψ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) :=
    (Φ.trans hMin).trans Φ.symm
  obtain ⟨C, -, hC⟩ := linearIndependent_basis_cocompact hli
  have hbdd_of (g : X ≃ᵢ X) (hg : ∀ a ∈ A, g * a * g⁻¹ ∈ A ∧ g⁻¹ * a * g ∈ A)
      (φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)))
      (hφ : ∀ p, (Φ (φ p) : X) = g (Φ p : X)) (y : Y) :
      ∃ M : ℝ, ∀ u : EuclideanSpace ℝ (Fin k),
        dist (φ (WithLp.toLp 2 (y, u))).fst (φ (WithLp.toLp 2 (y, 0))).fst ≤ M := by
    refine ⟨C, fun u ↦ ?_⟩
    obtain ⟨z, hz⟩ := hC u
    let a : A := e.symm (Multiplicative.ofAdd z)
    let a' : A := ⟨g * a.1 * g⁻¹, (hg a.1 a.2).1⟩
    have hwa : Multiplicative.toAdd (w a) =
        ∑ i : Fin k, (z i : ℝ) •
          Multiplicative.toAdd (w (e.symm (Multiplicative.ofAdd (Pi.single i 1)))) :=
      hom_sum_eq_w e w z
    have hshift : (φ (WithLp.toLp 2 (y, Multiplicative.toAdd (w a)))).fst =
        (φ (WithLp.toLp 2 (y, 0))).fst := by
      have h1 : g (Φ (WithLp.toLp 2 (y, Multiplicative.toAdd (w a))) : X) =
          a'.1 (g (Φ (WithLp.toLp 2 (y, 0)) : X)) := by
        have hka : g (a.1 (Φ (WithLp.toLp 2 (y, 0)) : X)) =
            a'.1 (g (Φ (WithLp.toLp 2 (y, 0)) : X)) := by
          change g (a.1 _) = g (a.1 (g.symm (g _))); rw [g.symm_apply_apply]
        rw [← hka, hact a y 0, zero_add]
      set q0 := φ (WithLp.toLp 2 (y, 0))
      have hq0 : q0 = WithLp.toLp 2 (q0.fst, q0.snd) := (WithLp.equiv 2 _).injective rfl
      have h2 : (Φ (φ (WithLp.toLp 2 (y, Multiplicative.toAdd (w a)))) : X) =
          (Φ (WithLp.toLp 2 (q0.fst, q0.snd + Multiplicative.toAdd (w a'))) : X) := by
        rw [hφ, h1, ← hφ (WithLp.toLp 2 (y, 0)), show φ (WithLp.toLp 2 (y, 0)) =
          WithLp.toLp 2 (q0.fst, q0.snd) from hq0, hact a' q0.fst q0.snd]
      exact congrArg (fun p ↦ p.fst) (Φ.injective (Subtype.ext h2))
    rw [← hshift]
    calc dist (φ (WithLp.toLp 2 (y, u))).fst
          (φ (WithLp.toLp 2 (y, Multiplicative.toAdd (w a)))).fst
        ≤ dist (φ (WithLp.toLp 2 (y, u)))
            (φ (WithLp.toLp 2 (y, Multiplicative.toAdd (w a)))) := WithLp.dist_fst_le _ _
      _ = dist (WithLp.toLp 2 (y, u)) (WithLp.toLp 2 (y, Multiplicative.toAdd (w a))) :=
          φ.dist_eq _ _
      _ = dist (Multiplicative.toAdd (w a)) u := by
          have hsq : dist (WithLp.toLp 2 (y, u))
              (WithLp.toLp 2 (y, Multiplicative.toAdd (w a))) ^ 2 =
              dist (Multiplicative.toAdd (w a)) u ^ 2 := by
            rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add, dist_comm]
          nlinarith [dist_nonneg (x := WithLp.toLp 2 (y, u))
            (y := WithLp.toLp 2 (y, Multiplicative.toAdd (w a))),
            dist_nonneg (x := Multiplicative.toAdd (w a)) (y := u)]
      _ ≤ C := hwa ▸ hz
  obtain ⟨hY, hE, hψ⟩ := isometryEquiv_withLpProd_split_of_fst_bdd ψ
    (hbdd_of h hnorm ψ fun p ↦ by simp [ψ, hMin])
    (hbdd_of h⁻¹ hnorm_inv ψ.symm fun p ↦ by
      have h1 : ψ.symm p = Φ.symm (hMin.symm (Φ p)) := rfl
      rw [h1, Φ.apply_symm_apply]; rfl)
  refine ⟨hY, hE, fun y u ↦ ?_⟩
  have h1 := congrArg (fun p ↦ (Φ p : X)) (hψ y u)
  simpa [ψ, hMin] using h1

end FlatTorus

end Metric
