module

public import PaperLib.Geometry.Metric.Alexandrov.TangentConeDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Flat Geodesic Law, Cone Addition, and Reversible Hilbert Subcone on Tangent Cones

On any metric space $(X, d)$ satisfying both an upper curvature bound `Metric.IsCATKappaSpace κ X`
($\kappa \in \mathbb{R}$) and a lower Alexandrov curvature bound `Metric.IsCBB k X`
($k \in \mathbb{R}$), every tangent cone `Metric.TangentCone κ hX b` is simultaneously a complete
$\mathrm{CAT}(0)$ space and a $\mathrm{CBB}(0)$ space. Following Ohta (2012) and Yokota (2012),
we develop:

1. **Flat geodesic law and cone addition** (`Metric.TangentCone.coneAdd`): exact Euclidean
   squared-distance identity along minimizing geodesics `TauCeti.catZeroGeodesic`, affinity of
   `Metric.TangentCone.inner`, commutative cancellative monoid identities, positive homogeneity,
   and `w.norm`-Lipschitz continuity of the cosine pairing.
2. **Reversible Hilbert subcone** (`Metric.TangentCone.IsReversible`,
   `Metric.TangentCone.ReversibleSubcone`): closedness of the antipodal subcone
   $L_b \subseteq C_b X$, real Hilbert space instances isometric to $L_b$, canonical retraction
   `Metric.TangentCone.toReversibleSubcone`, and the finite-dimension bound
   `Metric.TangentCone.finrank_reversibleSubcone_le_dimH`
   ($\dim_{\mathbb{R}} L_b \le \dim_{\mathrm{H}} X$).

## Main declarations

- `Metric.TangentCone.dist_sq_eq_inner`, `Metric.TangentCone.eq_of_forall_inner_eq`:
  pairing formula for squared cone distance and pairing extensionality.
- `Metric.TangentCone.dist_catZeroGeodesic_sq_eq`, `Metric.TangentCone.inner_catZeroGeodesic_right`,
  `Metric.TangentCone.inner_catZeroGeodesic_left`: flat geodesic law and inner-product affinity.
- `Metric.TangentCone.coneAdd`, `Metric.TangentCone.inner_coneAdd_right`,
  `Metric.TangentCone.inner_coneAdd_left`,
  `Metric.TangentCone.abs_inner_sub_inner_le_norm_mul_dist`:
  cone addition and Lipschitz pairing bound.
- `Metric.TangentCone.IsReversible`, `Metric.TangentCone.isClosed_setOf_isReversible`,
  `Metric.TangentCone.ReversibleSubcone`, `Metric.TangentCone.toReversibleSubcone`,
  `Metric.TangentCone.finrank_reversibleSubcone_le_dimH`: the reversible real Hilbert subcone
  $L_b \subseteq C_b X$.

## References

- S. Ohta, *Barycenters in Alexandrov spaces of curvature bounded below*, Adv. Geom. **12** (2012),
  571–587, Lemma 4.6 and Theorem 4.11.
- T. Yokota, *Rigidity of spaces with curvature bounded from below and above*, Adv. Geom. **12**
  (2012), 243–274, Theorem 45.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, AMS, 2001, Chapters 4 and 10.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Metric

namespace TangentCone

/-! ### Part 1: Flat Geodesic Law and Cone Addition on Tangent Cones -/

section ConeAddition

variable {κ k : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X}

/-- Squared cone distance expressed purely in terms of `Metric.TangentCone.inner`. -/
theorem dist_sq_eq_inner (p q : TangentCone κ hX b) :
    dist p q ^ 2 = inner p p + inner q q - 2 * inner p q := by
  rw [inner_self, inner_self, inner_def]; ring

/-- Squared cone distance decomposed symmetrically as
`(inner p p - inner p q) + (inner q q - inner q p)`. -/
theorem dist_sq_eq_sub_inner (p q : TangentCone κ hX b) :
    dist p q ^ 2 = (inner p p - inner p q) + (inner q q - inner q p) := by
  rw [dist_sq_eq_inner, inner_comm q p]; ring

/-- Pairing extensionality on `Metric.TangentCone`. -/
theorem eq_of_forall_inner_eq {p q : TangentCone κ hX b}
    (h : ∀ w : TangentCone κ hX b, inner w p = inner w q) : p = q := by
  have hp := h p; have hq := h q; rw [inner_comm q p] at hq
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by rw [dist_sq_eq_inner]; linarith))

/-- **Flat geodesic squared-distance law on tangent cones**: minimizing geodesics in
`Metric.TangentCone κ hX b` satisfy the exact Euclidean comparison identity. -/
theorem dist_catZeroGeodesic_sq_eq (hcbb : IsCBB k X) (w u v : TangentCone κ hX b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist w (TauCeti.catZeroGeodesic u v t) ^ 2 =
      (1 - t) * dist w u ^ 2 + t * dist w v ^ 2 - t * (1 - t) * dist u v ^ 2 := by
  let instCBB : TauCeti.IsCBBZeroSpace (TangentCone κ hX b) := tangentCone_isCBBZeroSpace hX hcbb b
  exact (TauCeti.isGeodesicSegment_catZeroGeodesic u v).dist_sq_eq w ht

/-- Right affinity of `Metric.TangentCone.inner` along minimizing geodesics when $X$ is
$\mathrm{CBB}(k)$. -/
theorem inner_catZeroGeodesic_right (hcbb : IsCBB k X) (w u v : TangentCone κ hX b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    inner w (TauCeti.catZeroGeodesic u v t) = (1 - t) * inner w u + t * inner w v := by
  have hw := dist_catZeroGeodesic_sq_eq hcbb w u v ht
  have h0 := dist_catZeroGeodesic_sq_eq hcbb 0 u v ht
  rw [dist_comm 0 _, dist_comm 0 u, dist_comm 0 v, ← norm_def, ← norm_def, ← norm_def] at h0
  rw [inner_def, inner_def, inner_def, h0, hw]; ring

/-- Left affinity of `Metric.TangentCone.inner` along minimizing geodesics when $X$ is
$\mathrm{CBB}(k)$. -/
theorem inner_catZeroGeodesic_left (hcbb : IsCBB k X) (u v w : TangentCone κ hX b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    inner (TauCeti.catZeroGeodesic u v t) w = (1 - t) * inner u w + t * inner v w := by
  rw [inner_comm, inner_catZeroGeodesic_right hcbb w u v ht, inner_comm w u, inner_comm w v]

/-- Cone addition $u \oplus v \coloneqq 2 \cdot \gamma_{u, v}(1 / 2)$ on
`Metric.TangentCone κ hX b`. -/
noncomputable def coneAdd (u v : TangentCone κ hX b) : TangentCone κ hX b :=
  smul 2 (TauCeti.catZeroGeodesic u v (1 / 2))

/-- Definitional equation for `Metric.TangentCone.coneAdd`. -/
theorem coneAdd_def (u v : TangentCone κ hX b) :
    coneAdd u v = smul 2 (TauCeti.catZeroGeodesic u v (1 / 2)) := rfl

/-- Cosine pairing is right-additive with respect to `Metric.TangentCone.coneAdd`. -/
theorem inner_coneAdd_right (hcbb : IsCBB k X) (w u v : TangentCone κ hX b) :
    inner w (coneAdd u v) = inner w u + inner w v := by
  rw [coneAdd_def, inner_smul_right zero_le_two,
    inner_catZeroGeodesic_right hcbb w u v ⟨by norm_num, by norm_num⟩]; ring

/-- Cosine pairing is left-additive with respect to `Metric.TangentCone.coneAdd`. -/
theorem inner_coneAdd_left (hcbb : IsCBB k X) (u v w : TangentCone κ hX b) :
    inner (coneAdd u v) w = inner u w + inner v w := by
  rw [inner_comm, inner_coneAdd_right hcbb w u v, inner_comm w u, inner_comm w v]

/-- Squared norm expansion for cone addition. -/
theorem norm_coneAdd_sq (hcbb : IsCBB k X) (u v : TangentCone κ hX b) :
    (coneAdd u v).norm ^ 2 = u.norm ^ 2 + v.norm ^ 2 + 2 * inner u v := by
  rw [← inner_self, inner_coneAdd_left hcbb, inner_coneAdd_right hcbb, inner_coneAdd_right hcbb,
    inner_self, inner_self, inner_comm v u]; ring

/-- Triangle inequality for the cone norm under `coneAdd`. -/
theorem norm_coneAdd_le (hcbb : IsCBB k X) (u v : TangentCone κ hX b) :
    (coneAdd u v).norm ≤ u.norm + v.norm := by
  have hcs := (abs_le.1 (abs_inner_le_norm_mul_norm u v)).2
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg u) (norm_nonneg v))).1
    (by rw [norm_coneAdd_sq hcbb]; nlinarith)

/-- Commutativity of `Metric.TangentCone.coneAdd` on $\mathrm{CAT}(\kappa) + \mathrm{CBB}(k)$
spaces. -/
theorem coneAdd_comm (hcbb : IsCBB k X) (u v : TangentCone κ hX b) :
    coneAdd u v = coneAdd v u :=
  eq_of_forall_inner_eq fun w ↦ by simp only [inner_coneAdd_right hcbb, add_comm]

/-- Associativity of `Metric.TangentCone.coneAdd` on $\mathrm{CAT}(\kappa) + \mathrm{CBB}(k)$
spaces. -/
theorem coneAdd_assoc (hcbb : IsCBB k X) (u v z : TangentCone κ hX b) :
    coneAdd (coneAdd u v) z = coneAdd u (coneAdd v z) :=
  eq_of_forall_inner_eq fun w ↦ by simp only [inner_coneAdd_right hcbb, add_assoc]

/-- Left identity law for `Metric.TangentCone.coneAdd`. -/
theorem zero_coneAdd (hcbb : IsCBB k X) (u : TangentCone κ hX b) : coneAdd 0 u = u :=
  eq_of_forall_inner_eq fun w ↦ by rw [inner_coneAdd_right hcbb, inner_zero_right, zero_add]

/-- Right identity law for `Metric.TangentCone.coneAdd`. -/
theorem coneAdd_zero (hcbb : IsCBB k X) (u : TangentCone κ hX b) : coneAdd u 0 = u :=
  eq_of_forall_inner_eq fun w ↦ by rw [inner_coneAdd_right hcbb, inner_zero_right, add_zero]

/-- Nonnegative homogeneity distributes over `Metric.TangentCone.coneAdd`. -/
theorem smul_coneAdd (hcbb : IsCBB k X) {c : ℝ} (hc : 0 ≤ c) (u v : TangentCone κ hX b) :
    smul c (coneAdd u v) = coneAdd (smul c u) (smul c v) :=
  eq_of_forall_inner_eq fun w ↦ by
    simp only [inner_smul_right hc, inner_coneAdd_right hcbb, mul_add]

/-- Translation invariance of the tangent cone metric under right `coneAdd`. -/
theorem dist_coneAdd_right (hcbb : IsCBB k X) (u v x : TangentCone κ hX b) :
    dist (coneAdd u x) (coneAdd v x) = dist u v :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    simp only [dist_sq_eq_inner, inner_coneAdd_left hcbb, inner_coneAdd_right hcbb,
      inner_comm x u, inner_comm x v]; ring)

/-- Lipschitz continuity of `Metric.TangentCone.inner w` with constant `w.norm` on $\mathrm{CBB}(k)$
spaces. -/
theorem abs_inner_sub_inner_le_norm_mul_dist (hcbb : IsCBB k X) (w u v : TangentCone κ hX b) :
    |inner w u - inner w v| ≤ w.norm * dist u v := by
  have hone (p q : TangentCone κ hX b) : inner w q - inner w p ≤ w.norm * dist p q := by
    by_cases hw0 : w.norm = 0
    · obtain rfl := norm_eq_zero_iff.1 hw0; simp
    have hw_pos : 0 < w.norm := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    by_cases hδ : inner w q - inner w p ≤ 0
    · exact hδ.trans (mul_nonneg (norm_nonneg w) dist_nonneg)
    push Not at hδ; set s : ℝ := (inner w q - inner w p) / w.norm ^ 2
    have hs : 0 ≤ s := div_nonneg hδ.le (sq_nonneg w.norm)
    have hnn : 0 ≤ dist (coneAdd p (smul s w)) q ^ 2 := sq_nonneg _
    have h1 : inner (coneAdd p (smul s w)) (coneAdd p (smul s w)) =
        inner p p + 2 * s * inner w p + s ^ 2 * w.norm ^ 2 := by
      simp only [inner_coneAdd_left hcbb, inner_coneAdd_right hcbb, inner_smul_right hs,
        inner_smul_left hs, inner_comm p w, inner_self w]; ring
    rw [dist_sq_eq_inner, h1, inner_coneAdd_left hcbb, inner_smul_left hs] at hnn
    have hval : s * (2 * (inner w q - inner w p) - s * w.norm ^ 2) =
        (inner w q - inner w p) ^ 2 / w.norm ^ 2 := by
      dsimp only [s]; field_simp [hw_pos.ne']; ring
    have hmul : (inner w q - inner w p) ^ 2 ≤ (w.norm * dist p q) ^ 2 := by
      rw [mul_pow, mul_comm (w.norm ^ 2), ← div_le_iff₀ (sq_pos_of_pos hw_pos)]
      linarith [dist_sq_eq_inner p q]
    exact (sq_le_sq₀ hδ.le (mul_nonneg (norm_nonneg w) dist_nonneg)).1 hmul
  exact abs_le.2
    ⟨by linarith [hone u v], by have h2 := hone v u; rw [dist_comm v u] at h2; linarith⟩

end ConeAddition

/-! ### Part 2: The Reversible Hilbert Subcone $L_b \subseteq C_b X$ -/

section ReversibleHilbertSubcone

/-- A tangent vector $v \in C_b X$ is *reversible* if there exists an antipode $v' \in C_b X$ such
that $\langle w, v \rangle + \langle w, v' \rangle = 0$ for all $w \in C_b X$. -/
def IsReversible {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X}
    (v : TangentCone κ hX b) : Prop :=
  ∃ v' : TangentCone κ hX b, ∀ w : TangentCone κ hX b, inner w v + inner w v' = 0

/-- Definitional equality for `Metric.TangentCone.IsReversible`. -/
theorem isReversible_def {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X}
    (v : TangentCone κ hX b) :
    IsReversible v =
      (∃ v' : TangentCone κ hX b, ∀ w : TangentCone κ hX b, inner w v + inner w v' = 0) := rfl

/-- Characterization of `Metric.TangentCone.IsReversible`. -/
theorem isReversible_iff {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X}
    {v : TangentCone κ hX b} :
    IsReversible v ↔
      ∃ v' : TangentCone κ hX b, ∀ w : TangentCone κ hX b, inner w v + inner w v' = 0 := Iff.rfl

/-- On a $\mathrm{CAT}(\kappa) + \mathrm{CBB}(k)$ space, $v$ is reversible iff $v \oplus v' = 0$
for some $v' \in C_b X$. -/
theorem isReversible_iff_exists_coneAdd_eq_zero {κ k : ℝ} {X : Type*} [MetricSpace X]
    {hX : IsCATKappaSpace κ X} (hcbb : IsCBB k X) {b : X} {v : TangentCone κ hX b} :
    IsReversible v ↔ ∃ v' : TangentCone κ hX b, coneAdd v v' = 0 :=
  ⟨fun ⟨v', hv'⟩ ↦ ⟨v', eq_of_forall_inner_eq fun w ↦ by
    rw [inner_coneAdd_right hcbb, inner_zero_right, hv']⟩,
   fun ⟨v', hv'⟩ ↦ ⟨v', fun w ↦ by rw [← inner_coneAdd_right hcbb, hv', inner_zero_right]⟩⟩

/-- The cone origin `0` is reversible. -/
theorem isReversible_zero {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X} :
    IsReversible (0 : TangentCone κ hX b) := ⟨0, fun w ↦ by simp⟩

/-- Reversibility is closed under cone addition. -/
theorem IsReversible.coneAdd {κ k : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X}
    (hcbb : IsCBB k X) {b : X} {u v : TangentCone κ hX b}
    (hu : IsReversible u) (hv : IsReversible v) : IsReversible (coneAdd u v) := by
  obtain ⟨u', hu'⟩ := hu; obtain ⟨v', hv'⟩ := hv
  exact ⟨TangentCone.coneAdd u' v', fun w ↦ by
    rw [inner_coneAdd_right hcbb, inner_coneAdd_right hcbb]; linarith [hu' w, hv' w]⟩

/-- Reversibility is preserved by nonnegative radial scaling. -/
theorem IsReversible.smul {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {b : X}
    {c : ℝ} (hc : 0 ≤ c) {v : TangentCone κ hX b} (hv : IsReversible v) :
    IsReversible (TangentCone.smul c v) := by
  obtain ⟨v', hv'⟩ := hv
  exact ⟨TangentCone.smul c v', fun w ↦ by
    rw [inner_smul_right hc, inner_smul_right hc, ← mul_add, hv' w, mul_zero]⟩

private lemma dist_antipode_eq {κ : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X}
    {b : X} {u u' v v' : TangentCone κ hX b}
    (hu : ∀ w, inner w u + inner w u' = 0) (hv : ∀ w, inner w v + inner w v' = 0) :
    dist u' v' = dist u v :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_inner, dist_sq_eq_inner]
    linarith [hu u', hu u, inner_comm u' u, hv v', hv v, inner_comm v' v,
      hv u', hu v, inner_comm v u', inner_comm v u])

/-- **Closedness of the reversible subcone**: `{v : TangentCone κ hX b | IsReversible v}` is
closed. -/
theorem isClosed_setOf_isReversible {κ : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (b : X) : IsClosed {v : TangentCone κ hX b | IsReversible v} := by
  rw [← isSeqClosed_iff_isClosed]; intro u v hu hv_lim; choose u' hu' using hu
  have hcauchy : CauchySeq u' := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hv_lim.cauchySeq) ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [dist_antipode_eq (hu' m) (hu' n)]; exact hN m hm n hn⟩
  obtain ⟨v', hv'_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v', fun w ↦ tendsto_nhds_unique (((continuous_inner.comp (continuous_const.prodMk
    continuous_id)).tendsto v |>.comp hv_lim).add ((continuous_inner.comp
    (continuous_const.prodMk continuous_id)).tendsto v' |>.comp hv'_lim))
    (tendsto_const_nhds.congr fun n ↦ (hu' n w).symm)⟩

/-- The reversible Hilbert subcone $L_b \subseteq C_b X$ of a $\mathrm{CAT}(\kappa)$ and
$\mathrm{CBB}(k)$ space, packaged as an extensional subtype carrier. -/
@[ext]
structure ReversibleSubcone {κ k : ℝ} {X : Type*} [MetricSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (b : X) where
  /-- Underlying tangent cone element in `Metric.TangentCone κ hX b`. -/
  val : TangentCone κ hX b
  /-- Proof that `val` admits an antipode in `Metric.TangentCone κ hX b`. -/
  property : IsReversible val

namespace ReversibleSubcone
section HilbertInstances
variable {κ k : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {hcbb : IsCBB k X}
  {b : X}

/-- The coercion `ReversibleSubcone.val` into `Metric.TangentCone` is injective. -/
theorem val_injective :
    Function.Injective (ReversibleSubcone.val (hX := hX) (hcbb := hcbb) (b := b)) :=
  fun _ _ ↦ ReversibleSubcone.ext

noncomputable instance instZero : Zero (ReversibleSubcone hX hcbb b) := ⟨⟨0, isReversible_zero⟩⟩

/-- The origin of `ReversibleSubcone` maps to `0` in `Metric.TangentCone`. -/
@[simp, grind =] theorem val_zero : (0 : ReversibleSubcone hX hcbb b).val = 0 := rfl

noncomputable instance instAdd : Add (ReversibleSubcone hX hcbb b) :=
  ⟨fun u v ↦ ⟨coneAdd u.val v.val, u.property.coneAdd hcbb v.property⟩⟩

/-- Addition on `ReversibleSubcone` maps to `coneAdd` in `Metric.TangentCone`. -/
@[simp, grind =] theorem val_add (u v : ReversibleSubcone hX hcbb b) :
    (u + v).val = coneAdd u.val v.val := rfl

noncomputable instance instNeg : Neg (ReversibleSubcone hX hcbb b) :=
  ⟨fun u ↦ ⟨Exists.choose (isReversible_iff.1 u.property), isReversible_iff.2
    ⟨u.val, fun w ↦ by linarith [Exists.choose_spec (isReversible_iff.1 u.property) w]⟩⟩⟩

/-- Cosine pairing against `-u` negates the cosine pairing against `u`. -/
theorem inner_val_neg (u : ReversibleSubcone hX hcbb b) (w : TangentCone κ hX b) :
    TangentCone.inner w (-u).val = -TangentCone.inner w u.val := by
  have h := Exists.choose_spec (isReversible_iff.1 u.property) w
  change TangentCone.inner w (Exists.choose (isReversible_iff.1 u.property)) = _; linarith

noncomputable instance instAddCommGroup : AddCommGroup (ReversibleSubcone hX hcbb b) where
  add_assoc u v z := ReversibleSubcone.ext (coneAdd_assoc hcbb u.val v.val z.val)
  zero_add u := ReversibleSubcone.ext (zero_coneAdd hcbb u.val)
  add_zero u := ReversibleSubcone.ext (coneAdd_zero hcbb u.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    rw [val_add, val_zero, inner_coneAdd_right hcbb, inner_val_neg, inner_zero_right]; ring
  add_comm u v := ReversibleSubcone.ext (coneAdd_comm hcbb u.val v.val)

noncomputable instance instSMulReal : SMul ℝ (ReversibleSubcone hX hcbb b) where
  smul c u := if hc : 0 ≤ c then ⟨TangentCone.smul c u.val, u.property.smul hc⟩
    else ⟨TangentCone.smul (-c) (-u).val, (-u).property.smul (by linarith)⟩

/-- Nonnegative scalar multiplication on `ReversibleSubcone` coincides with `TangentCone.smul`. -/
theorem val_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ReversibleSubcone hX hcbb b) :
    (c • u).val = TangentCone.smul c u.val := by
  change (if hc : 0 ≤ c then ⟨TangentCone.smul c u.val, u.property.smul hc⟩
    else (⟨TangentCone.smul (-c) (-u).val, _⟩ : ReversibleSubcone hX hcbb b)).val = _
  rw [dite_eq_left hc]

/-- Cosine pairing is linear in scalar multiplication on `ReversibleSubcone`. -/
theorem inner_val_smul (c : ℝ) (u : ReversibleSubcone hX hcbb b) (w : TangentCone κ hX b) :
    TangentCone.inner w (c • u).val = c * TangentCone.inner w u.val := by
  by_cases hc : 0 ≤ c
  · rw [val_smul_of_nonneg hc, inner_smul_right hc]
  · have hv : (c • u).val = TangentCone.smul (-c) (-u).val := by
      change (if hc : 0 ≤ c then ⟨TangentCone.smul c u.val, u.property.smul hc⟩
        else (⟨TangentCone.smul (-c) (-u).val, _⟩ : ReversibleSubcone hX hcbb b)).val = _
      rw [dite_eq_right hc]
    rw [hv, inner_smul_right (by linarith : 0 ≤ -c), inner_val_neg]; ring

noncomputable instance instModuleReal : Module ℝ (ReversibleSubcone hX hcbb b) where
  one_smul u := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    rw [inner_val_smul, one_mul]
  mul_smul a c u := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    simp only [inner_val_smul, mul_assoc]
  smul_zero a := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    rw [inner_val_smul, val_zero, inner_zero_right, mul_zero]
  smul_add a u v := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    simp only [inner_val_smul, val_add, inner_coneAdd_right hcbb, mul_add]
  add_smul a c u := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    simp only [inner_val_smul, val_add, inner_coneAdd_right hcbb, add_mul]
  zero_smul u := ReversibleSubcone.ext <| eq_of_forall_inner_eq fun w ↦ by
    rw [inner_val_smul, zero_mul, val_zero, inner_zero_right]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ReversibleSubcone hX hcbb b) where
  norm u := u.val.norm
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v z := dist_triangle u.val v.val z.val
  edist_dist u v := edist_dist u.val v.val
  dist_eq u v := by
    rw [dist_comm]
    refine (sq_eq_sq₀ dist_nonneg (TangentCone.norm_nonneg _)).1 ?_
    have hsub : (-u + v).val = coneAdd v.val (-u).val := by rw [add_comm, val_add]
    have hu_self : TangentCone.inner (-u).val (-u).val = TangentCone.inner u.val u.val := by
      rw [inner_val_neg, inner_comm (-u).val u.val, inner_val_neg, neg_neg]
    have hvu : TangentCone.inner v.val (-u).val = -TangentCone.inner u.val v.val := by
      rw [inner_val_neg, inner_comm v.val u.val]
    rw [hsub, dist_sq_eq_inner, ← inner_self, inner_coneAdd_left hcbb, inner_coneAdd_right hcbb,
      inner_coneAdd_right hcbb, inner_comm (-u).val v.val, hvu, hu_self,
      TangentCone.inner_comm v.val u.val]; ring
  eq_of_dist_eq_zero h := ReversibleSubcone.ext (dist_eq_zero.1 h)

/-- The Hilbert norm on `ReversibleSubcone` equals the tangent cone norm. -/
@[simp, grind =] theorem norm_eq (u : ReversibleSubcone hX hcbb b) : ‖u‖ = u.val.norm := rfl

/-- The induced metric on `ReversibleSubcone` equals the tangent cone metric. -/
@[simp, grind =] theorem dist_val (u v : ReversibleSubcone hX hcbb b) :
    dist u.val v.val = dist u v := rfl

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (ReversibleSubcone hX hcbb b) where
  norm_smul_le c u := by
    rw [Real.norm_eq_abs, norm_eq, norm_eq]
    refine (sq_le_sq₀ (TangentCone.norm_nonneg _)
      (mul_nonneg (abs_nonneg c) (TangentCone.norm_nonneg _))).1 ?_
    rw [← inner_self, inner_val_smul, inner_comm, inner_val_smul, inner_self, mul_pow, sq_abs]
    exact le_of_eq (by ring)
  inner u v := TangentCone.inner u.val v.val
  norm_sq_eq_re_inner u := by simp only [RCLike.re_to_real, norm_eq]; exact (inner_self u.val).symm
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]; exact inner_comm v.val u.val
  add_left u v z := inner_coneAdd_left hcbb u.val v.val z.val
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial]; rw [inner_comm, inner_val_smul, inner_comm]

/-- The real inner product on `ReversibleSubcone` equals `Metric.TangentCone.inner`. -/
@[simp, grind =] theorem inner_eq (u v : ReversibleSubcone hX hcbb b) :
    Inner.inner ℝ u v = TangentCone.inner u.val v.val := rfl

/-- The inclusion `ReversibleSubcone.val : L_b → C_b X` is an isometry. -/
theorem isometry_val : Isometry (ReversibleSubcone.val (hX := hX) (hcbb := hcbb) (b := b)) :=
  Isometry.of_dist_eq dist_val

noncomputable instance instCompleteSpace : CompleteSpace (ReversibleSubcone hX hcbb b) := by
  rw [completeSpace_iff_isComplete_range
    (isometry_val (hX := hX) (hcbb := hcbb) (b := b)).isUniformInducing]
  have hrange : range (ReversibleSubcone.val (hX := hX) (hcbb := hcbb) (b := b)) =
      {v : TangentCone κ hX b | IsReversible v} :=
    Set.ext fun v ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.property, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
  rw [hrange]; exact (isClosed_setOf_isReversible hX b).isComplete

end HilbertInstances
end ReversibleSubcone

section RetractionAndDim

variable {κ k : ℝ} {X : Type*} [MetricSpace X] {hX : IsCATKappaSpace κ X} {hcbb : IsCBB k X}
  {b : X}

/-- Canonical retraction $\iota_b : C_b X \to L_b$, restricting to the isometric inverse of
`ReversibleSubcone.val` on reversible vectors and mapping non-reversible vectors to $0$. -/
noncomputable def toReversibleSubcone (hcbb : IsCBB k X) (v : TangentCone κ hX b) :
    ReversibleSubcone hX hcbb b := by
  classical exact if hv : IsReversible v then ⟨v, hv⟩ else 0

/-- On reversible tangent vectors, `ReversibleSubcone.val (toReversibleSubcone hcbb v) = v`. -/
@[simp, grind =]
theorem val_toReversibleSubcone_of_isReversible {v : TangentCone κ hX b} (hv : IsReversible v) :
    (toReversibleSubcone hcbb v).val = v := by classical simp [toReversibleSubcone, hv]

/-- The canonical retraction into `ReversibleSubcone` does not increase the norm. -/
theorem norm_toReversibleSubcone_le (v : TangentCone κ hX b) :
    ‖toReversibleSubcone hcbb v‖ ≤ v.norm := by
  classical by_cases hv : IsReversible v
  · rw [ReversibleSubcone.norm_eq, val_toReversibleSubcone_of_isReversible hv]
  · simp [toReversibleSubcone, hv, TangentCone.norm_nonneg]

/-- When $(X, d)$ is geodesic of finite Hausdorff dimension, `ReversibleSubcone hX hcbb b` is
finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_reversibleSubcone_of_dimH_lt_top [TauCeti.IsGeodesicSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) (b : X) :
    FiniteDimensional ℝ (ReversibleSubcone hX hcbb b) := by
  have instProp : ProperSpace (TangentCone κ hX b) :=
    properSpace_tangentCone_of_dimH_lt_top hX hcbb hdim b
  have hsub : ReversibleSubcone.val '' Metric.closedBall (0 : ReversibleSubcone hX hcbb b) 1 =
      Metric.closedBall (0 : TangentCone κ hX b) 1 ∩ {v : TangentCone κ hX b | IsReversible v} := by
    ext v; simp only [mem_image, Metric.mem_closedBall, ← ReversibleSubcone.dist_val,
      ReversibleSubcone.val_zero, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨heq ▸ hu, heq ▸ u.property⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨v, h2⟩, h1, rfl⟩⟩
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos ?_
  rw [(ReversibleSubcone.isometry_val (hX := hX) (hcbb := hcbb)
    (b := b)).isEmbedding.isCompact_iff, hsub]
  exact (isCompact_closedBall (0 : TangentCone κ hX b) 1).inter_right
    (isClosed_setOf_isReversible hX b)

/-- Dimension bound: $\dim_{\mathbb{R}} L_b \le \dim_{\mathrm{H}}(X)$. -/
theorem finrank_reversibleSubcone_le_dimH [TauCeti.IsGeodesicSpace X]
    (hX : IsCATKappaSpace κ X) (hcbb : IsCBB k X) (hdim : dimH (Set.univ : Set X) < ⊤) (b : X) :
    (Module.finrank ℝ (ReversibleSubcone hX hcbb b) : ℝ≥0∞) ≤ dimH (Set.univ : Set X) := by
  have instFD : FiniteDimensional ℝ (ReversibleSubcone hX hcbb b) :=
    finiteDimensional_reversibleSubcone_of_dimH_lt_top hX hcbb hdim b
  calc (Module.finrank ℝ (ReversibleSubcone hX hcbb b) : ℝ≥0∞)
      = dimH (Set.univ : Set (ReversibleSubcone hX hcbb b)) :=
          (Real.dimH_univ_eq_finrank (ReversibleSubcone hX hcbb b)).symm
    _ = dimH (ReversibleSubcone.val '' (Set.univ : Set (ReversibleSubcone hX hcbb b))) :=
          (ReversibleSubcone.isometry_val.dimH_image _).symm
    _ ≤ dimH (Set.univ : Set (TangentCone κ hX b)) := dimH_mono (subset_univ _)
    _ = dimH (Set.univ : Set X) := dimH_tangentCone_eq hX hcbb b

end RetractionAndDim

end ReversibleHilbertSubcone

end TangentCone

end Metric

end
