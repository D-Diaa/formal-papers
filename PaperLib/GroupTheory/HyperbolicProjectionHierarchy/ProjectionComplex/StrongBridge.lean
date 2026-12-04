module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup

/-!
# Bridge from Strong BBF Projection Systems to Raw BBF Quasi-Trees of Spaces

Given a Bestvina–Bromberg–Fujiwara (BBF) projection family `Metric.IsBBFProjection θ π` with
strong modified projection distance `Metric.bbfModDist θ π`, threshold `50 * θ ≤ K`, edge length
`K ≤ L`, and connected strong projection graph `Metric.strongProjectionGraph (bbfModDist θ π) K`,
this module bridges the strong projection hierarchy back to the raw BBF hierarchy over the same
curve-graph models `(V, Γ)`:

1. **Quotient projection and extension graphs**:
   - `Metric.bbfModEqvSetoid`, `Metric.bbfExtThresh`, `Metric.bbfExtOrd`, `Metric.bbfExtImg`,
     `Metric.bbfExtWeight`, `Metric.strongBBFExtProj`: attaches to each curve-graph model
     `(V (μ y), Γ (μ y))` one leg and bridge system per `bbfModEqvOn θ π y`-equivalence class.
   - `Metric.isBBFProjection_strongBBFExtProj` and `Metric.projectionGraph_strongBBFExtProj_eq`:
     verifies `Metric.IsBBFProjection θ' π'` and exact graph equality
     `Metric.projectionGraph π' (K' : ℝ) = Metric.strongProjectionGraph (bbfModDist θ π) K`.
2. **Factor-level and blowup-level strong-to-raw bridges**:
   - `Metric.StrongQuasiTreeOfSpaces.exists_quasiTreeOfSpaces_isQuasiIsometricEmbedding`:
     constructs a geodesic `Metric.QuasiTreeOfSpaces π' K' L'` over uniform `(1, C₀')`-embedded
     metric-graph pieces modeling the same `(V, Γ)` together with a quasi-isometric embedding of
     `Metric.StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L`.
   - `Group.IsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup` and
     `Group.AdmitsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup`: every strong BBF subsurface
     blowup yields a raw BBF subsurface blowup under standard Lean axioms.

## Main declarations

- `Metric.bbfExtOffset`, `Metric.bbfExtOffset_def`, `Metric.bbfExtThresh`,
  `Metric.bbfExtThresh_def`, `Metric.bbfModEqvSetoid`, `Metric.bbfModEqvSetoid_iff`,
  `Metric.bbfExtOrd`, `Metric.bbfExtOrd_injective`, `Metric.bbfExtImg`, `Metric.bbfExtImg_def`,
  `Metric.exists_mem_proj_bbfExtImg`, `Metric.bbfExtWeight`, `Metric.bbfExtWeight_self`,
  `Metric.bbfExtWeight_of_ne`, `Metric.two_le_bbfExtWeight`, `Metric.bbfExtWeight_symm`,
  `Metric.bbfExtWeight_triangle`, `Metric.bbfExtWeight_le_thresh_iff`,
  `Metric.strongBBFExtGraph_connected`, `Metric.strongBBFExtProj`, `Metric.strongBBFExtProj_self`,
  `Metric.strongBBFExtProj_of_ne`, `Metric.isBBFProjection_strongBBFExtProj`,
  `Metric.projectionGraph_strongBBFExtProj_eq`
- `Metric.StrongQuasiTreeOfSpaces.exists_quasiTreeOfSpaces_isQuasiIsometricEmbedding`
- `Group.IsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup`,
  `Group.AdmitsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup`
-/

public section

open Set

namespace Metric

/-! ### 1. Scale Arithmetic and BBF Equivalence Quotient -/

section ScaleArithmetic

/-- Uniform integer offset ensuring bridge lengths dominate intra-piece distortion and exceed
`10 * θ * L₀ + 4`. -/
noncomputable def bbfExtOffset (θ L₀ C₀ : ℝ) : ℕ :=
  Nat.ceil (max (10 * θ * L₀ + 4) (4 * L₀ * θ + C₀ + 1))

/-- Definitional unfolding of `Metric.bbfExtOffset`. -/
theorem bbfExtOffset_def (θ L₀ C₀ : ℝ) :
    bbfExtOffset θ L₀ C₀ = Nat.ceil (max (10 * θ * L₀ + 4) (4 * L₀ * θ + C₀ + 1)) := by
  dsimp only [bbfExtOffset]

private noncomputable def bbfExtScaleInt (L₀ K r : ℝ) : ℤ :=
  if r ≤ K then ⌊L₀ * r⌋ else ⌊L₀ * K⌋ + 1 + ⌊L₀ * (r - K)⌋

private noncomputable def bbfExtScaleNat (L₀ K r : ℝ) : ℕ :=
  (bbfExtScaleInt L₀ K r).toNat

/-- Extension threshold `K' = ⌊L₀ * K⌋₊ + offset` bridging strong threshold `K` to the raw
extension graph threshold. -/
noncomputable def bbfExtThresh (θ K L₀ C₀ : ℝ) : ℕ :=
  ⌊L₀ * K⌋.toNat + bbfExtOffset θ L₀ C₀

/-- Definitional unfolding of `Metric.bbfExtThresh`. -/
theorem bbfExtThresh_def (θ K L₀ C₀ : ℝ) :
    bbfExtThresh θ K L₀ C₀ = ⌊L₀ * K⌋.toNat + bbfExtOffset θ L₀ C₀ := by
  dsimp only [bbfExtThresh]

private lemma four_le_bbfExtOffset {θ L₀ C₀ : ℝ} (hθ : 0 < θ) (hL₀ : 1 ≤ L₀) :
    4 ≤ bbfExtOffset θ L₀ C₀ := by
  have h1 : (4 : ℝ) ≤ 10 * θ * L₀ + 4 := by nlinarith
  have h2 : (4 : ℝ) ≤ (bbfExtOffset θ L₀ C₀ : ℝ) :=
    h1.trans ((le_max_left _ _).trans (Nat.le_ceil _))
  exact_mod_cast h2

private lemma ten_theta_mul_add_four_le_bbfExtOffset (θ L₀ C₀ : ℝ) :
    10 * θ * L₀ + 4 ≤ (bbfExtOffset θ L₀ C₀ : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

private lemma four_L₀_theta_add_C₀_add_one_le_bbfExtOffset (θ L₀ C₀ : ℝ) :
    4 * L₀ * θ + C₀ + 1 ≤ (bbfExtOffset θ L₀ C₀ : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

private lemma bbfExtScaleInt_nonneg {L₀ K r : ℝ} (hL₀ : 0 < L₀) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    0 ≤ bbfExtScaleInt L₀ K r := by
  dsimp only [bbfExtScaleInt]
  split_ifs with h
  · exact Int.floor_nonneg.mpr (mul_nonneg hL₀.le hr)
  · have hK0 : 0 ≤ ⌊L₀ * K⌋ := Int.floor_nonneg.mpr (mul_nonneg hL₀.le hK)
    have hrK : 0 ≤ ⌊L₀ * (r - K)⌋ := Int.floor_nonneg.mpr (mul_nonneg hL₀.le (by linarith))
    omega

private lemma bbfExtScaleNat_cast_eq {L₀ K r : ℝ} (hL₀ : 0 < L₀) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    (bbfExtScaleNat L₀ K r : ℝ) = (bbfExtScaleInt L₀ K r : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (bbfExtScaleInt_nonneg hL₀ hK hr)

private lemma bbfExtScaleNat_bounds {L₀ K r : ℝ} (hL₀ : 0 < L₀) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    L₀ * r - 1 < (bbfExtScaleNat L₀ K r : ℝ) ∧ (bbfExtScaleNat L₀ K r : ℝ) ≤ L₀ * r + 1 := by
  rw [bbfExtScaleNat_cast_eq hL₀ hK hr]
  dsimp only [bbfExtScaleInt]
  split_ifs with h
  · exact ⟨by linarith [Int.lt_floor_add_one (L₀ * r)], by linarith [Int.floor_le (L₀ * r)]⟩
  · push_cast
    have h1 := Int.floor_le (L₀ * K)
    have h2 := Int.lt_floor_add_one (L₀ * K)
    have h3 := Int.floor_le (L₀ * (r - K))
    have h4 := Int.lt_floor_add_one (L₀ * (r - K))
    constructor <;> linarith

private lemma bbfExtScaleNat_le_iff {L₀ K r : ℝ} (hL₀ : 0 < L₀) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    bbfExtScaleNat L₀ K r ≤ ⌊L₀ * K⌋.toNat ↔ r ≤ K := by
  have hK0 : 0 ≤ ⌊L₀ * K⌋ := Int.floor_nonneg.mpr (mul_nonneg hL₀.le hK)
  have hcast : (bbfExtScaleNat L₀ K r ≤ ⌊L₀ * K⌋.toNat) ↔ bbfExtScaleInt L₀ K r ≤ ⌊L₀ * K⌋ := by
    have hnn := bbfExtScaleInt_nonneg hL₀ hK hr
    dsimp only [bbfExtScaleNat]
    omega
  rw [hcast]
  dsimp only [bbfExtScaleInt]
  split_ifs with h
  · exact iff_of_true (Int.floor_mono (mul_le_mul_of_nonneg_left h hL₀.le)) h
  · refine iff_of_false (fun hle ↦ ?_) h
    have hrK : 0 ≤ ⌊L₀ * (r - K)⌋ := Int.floor_nonneg.mpr (mul_nonneg hL₀.le (by linarith))
    omega

end ScaleArithmetic

section ExtensionProj

universe u v

/-- Setoid on `{x : ι // x ≠ y}` identifying indices under `Metric.bbfModEqvOn θ π y`. -/
def bbfModEqvSetoid {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι) : Setoid {x : ι // x ≠ y} where
  r a b := bbfModEqvOn θ π y a.1 b.1
  iseqv :=
    ⟨fun a ↦ bbfModEqvOn_refl θ π y a.1,
     fun h ↦ bbfModEqvOn_symm h,
     fun h₁ h₂ ↦ bbfModEqvOn_trans h₁ h₂⟩

/-- Equivalence characterization of `Metric.bbfModEqvSetoid`. -/
theorem bbfModEqvSetoid_iff {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι) (a b : {x : ι // x ≠ y}) :
    (bbfModEqvSetoid θ π y).r a b ↔ bbfModEqvOn θ π y a.1 b.1 :=
  Iff.rfl

private lemma countable_bbfModEqvQuotient {ι : Type u} [Countable ι] {X : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι) :
    Countable (Quotient (bbfModEqvSetoid θ π y)) :=
  Quotient.mk_surjective.countable

/-- Chosen injective numbering `Quotient (bbfModEqvSetoid θ π y) → ℕ` for countable `ι`. -/
noncomputable def bbfExtOrd {ι : Type u} [Countable ι] {X : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι) :
    Quotient (bbfModEqvSetoid θ π y) → ℕ :=
  let _ := countable_bbfModEqvQuotient θ π y
  (exists_injective_nat (Quotient (bbfModEqvSetoid θ π y))).choose

/-- Injectivity of `Metric.bbfExtOrd θ π y`. -/
theorem bbfExtOrd_injective {ι : Type u} [Countable ι] {X : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι) :
    Function.Injective (bbfExtOrd θ π y) :=
  let _ := countable_bbfModEqvQuotient θ π y
  (exists_injective_nat (Quotient (bbfModEqvSetoid θ π y))).choose_spec

private noncomputable def bbfExtRepPt {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) : X y :=
  (hBBF.nonempty_proj c.out.2.symm).some

private lemma bbfExtRepPt_mem {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtRepPt hBBF y c ∈ π y c.out.1 :=
  (hBBF.nonempty_proj c.out.2.symm).some_mem

/-- Anchor map into `V (μ y)` sending each `bbfModEqvOn θ π y`-equivalence class `c` to the
`pieceEmb y`-image of a representative projection point in `π y c.out.1`. -/
noncomputable def bbfExtImg {ι : Type u} {M : Type u} {V : M → Type u}
    (μ : ι → M) {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) : V (μ y) :=
  pieceEmb y (bbfExtRepPt hBBF y c)

/-- Definitional unfolding of `Metric.bbfExtImg`. -/
theorem bbfExtImg_def {ι : Type u} {M : Type u} {V : M → Type u}
    (μ : ι → M) {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtImg μ hBBF pieceEmb y c = pieceEmb y (hBBF.nonempty_proj c.out.2.symm).some := by
  dsimp only [bbfExtImg, bbfExtRepPt]

/-- Representative membership witnessing `Metric.bbfExtImg μ hBBF pieceEmb y c = pieceEmb y r`
for some `r ∈ π y c.out.1`. -/
theorem exists_mem_proj_bbfExtImg {ι : Type u} {M : Type u} {V : M → Type u}
    (μ : ι → M) {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) :
    ∃ r ∈ π y c.out.1, bbfExtImg μ hBBF pieceEmb y c = pieceEmb y r :=
  ⟨bbfExtRepPt hBBF y c, bbfExtRepPt_mem hBBF y c, rfl⟩

/-- Symmetric integer bridge weights `w y c₁ c₂` over `Quotient (bbfModEqvSetoid θ π y)`. -/
noncomputable def bbfExtWeight {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ K L₀ C₀ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    (c₁ c₂ : Quotient (bbfModEqvSetoid θ π y)) : ℕ :=
  by classical
  exact if c₁ = c₂ then 2
    else bbfExtScaleNat L₀ K (bbfModDist θ π y c₁.out.1 c₂.out.1) + bbfExtOffset θ L₀ C₀

/-- Diagonal evaluation `Metric.bbfExtWeight θ K L₀ C₀ π y c c = 2`. -/
@[simp] theorem bbfExtWeight_self {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ K L₀ C₀ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtWeight θ K L₀ C₀ π y c c = 2 := by
  classical
  dsimp only [bbfExtWeight]
  simp only [↓reduceIte]

/-- Off-diagonal evaluation of `Metric.bbfExtWeight` for distinct classes `c₁ ≠ c₂`. -/
theorem bbfExtWeight_of_ne {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ K L₀ C₀ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    {c₁ c₂ : Quotient (bbfModEqvSetoid θ π y)} (hne : c₁ ≠ c₂) :
    bbfExtWeight θ K L₀ C₀ π y c₁ c₂ =
      (if bbfModDist θ π y c₁.out.1 c₂.out.1 ≤ K then
          ⌊L₀ * bbfModDist θ π y c₁.out.1 c₂.out.1⌋
        else ⌊L₀ * K⌋ + 1 + ⌊L₀ * (bbfModDist θ π y c₁.out.1 c₂.out.1 - K)⌋).toNat +
        bbfExtOffset θ L₀ C₀ := by
  classical
  dsimp only [bbfExtWeight, bbfExtScaleNat, bbfExtScaleInt]
  simp only [hne, ↓reduceIte]

/-- Lower bound `2 ≤ Metric.bbfExtWeight θ K L₀ C₀ π y c₁ c₂` whenever `0 < θ` and `1 ≤ L₀`. -/
theorem two_le_bbfExtWeight {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {θ K L₀ C₀ : ℝ} (hθ : 0 < θ) (hL₀ : 1 ≤ L₀) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    (c₁ c₂ : Quotient (bbfModEqvSetoid θ π y)) :
    2 ≤ bbfExtWeight θ K L₀ C₀ π y c₁ c₂ := by
  classical
  dsimp only [bbfExtWeight]
  split_ifs
  · exact le_rfl
  · have h4 := four_le_bbfExtOffset (C₀ := C₀) hθ hL₀
    omega

private lemma bbfExtWeight_self_le {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {θ K L₀ C₀ : ℝ} (hθ : 0 < θ) (hL₀ : 1 ≤ L₀) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    (c : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtWeight θ K L₀ C₀ π y c c ≤ bbfExtThresh θ K L₀ C₀ := by
  classical
  have h4 := four_le_bbfExtOffset (C₀ := C₀) hθ hL₀
  dsimp only [bbfExtWeight, bbfExtThresh]
  split_ifs with h
  · omega
  · exact (h rfl).elim

/-- Symmetry of the bridge weight function `Metric.bbfExtWeight`. -/
theorem bbfExtWeight_symm {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ K L₀ C₀ : ℝ) (π : ∀ i : ι, ι → Set (X i)) (y : ι)
    (c₁ c₂ : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtWeight θ K L₀ C₀ π y c₁ c₂ = bbfExtWeight θ K L₀ C₀ π y c₂ c₁ := by
  classical
  by_cases heq : c₁ = c₂
  · rw [heq]
  · have heq' : c₂ ≠ c₁ := Ne.symm heq
    simp only [bbfExtWeight, heq, heq', ↓reduceIte, bbfModDist_comm]

/-- Triangle inequality for the bridge weights `Metric.bbfExtWeight`. -/
theorem bbfExtWeight_triangle {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {θ K L₀ C₀ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (hK : 0 ≤ K) (hL₀ : 1 ≤ L₀) (y : ι)
    (a b c : Quotient (bbfModEqvSetoid θ π y)) :
    bbfExtWeight θ K L₀ C₀ π y a c ≤
      bbfExtWeight θ K L₀ C₀ π y a b + bbfExtWeight θ K L₀ C₀ π y b c := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
  by_cases hac : a = c
  · subst hac
    have hw := two_le_bbfExtWeight (K := K) (C₀ := C₀) hθ hL₀ π y a b
    have hdiag : bbfExtWeight θ K L₀ C₀ π y a a = 2 := by
      dsimp only [bbfExtWeight]
      simp only [↓reduceIte]
    omega
  · by_cases hab : a = b
    · subst hab; exact Nat.le_add_left _ _
    · by_cases hbc : b = c
      · subst hbc; exact Nat.le_add_right _ _
      · have hD := hBBF.isStrongBBFDist_bbfModDist
        have htri := hD.triangle a.out.2 b.out.2 c.out.2
        have hb_ac := bbfExtScaleNat_bounds hL₀p hK (bbfModDist_nonneg θ π y a.out.1 c.out.1)
        have hb_ab := bbfExtScaleNat_bounds hL₀p hK (bbfModDist_nonneg θ π y a.out.1 b.out.1)
        have hb_bc := bbfExtScaleNat_bounds hL₀p hK (bbfModDist_nonneg θ π y b.out.1 c.out.1)
        have hO := ten_theta_mul_add_four_le_bbfExtOffset θ L₀ C₀
        have hlt_real : (bbfExtWeight θ K L₀ C₀ π y a c : ℝ) <
            (bbfExtWeight θ K L₀ C₀ π y a b : ℝ) + (bbfExtWeight θ K L₀ C₀ π y b c : ℝ) := by
          simp only [bbfExtWeight, hac, hab, hbc, ↓reduceIte, Nat.cast_add]
          nlinarith
        exact_mod_cast hlt_real.le

private lemma dist_bbfExtImg_le_weight {ι : Type u} {M : Type u} {V : M → Type u}
    {Γ : ∀ m : M, SimpleGraph (V m)} (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, MetricSpace (X i)] {θ K L₀ C₀ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π) (hK : 0 ≤ K) (hL₀ : 1 ≤ L₀)
    {pieceEmb : ∀ i : ι, X i → V (μ i)}
    (hPiece : ∀ i : ι, @Metric.IsQuasiIsometricEmbedding (X i) (V (μ i)) inferInstance
      (hconnΓ (μ i)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb i))
    (y : ι) (c₁ c₂ : Quotient (bbfModEqvSetoid θ π y)) :
    ((Γ (μ y)).dist (bbfExtImg μ hBBF pieceEmb y c₁) (bbfExtImg μ hBBF pieceEmb y c₂) : ℝ) ≤
      (bbfExtWeight θ K L₀ C₀ π y c₁ c₂ : ℝ) := by
  classical
  by_cases heq : c₁ = c₂
  · rw [heq, SimpleGraph.dist_self, Nat.cast_zero]
    exact Nat.cast_nonneg _
  · have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
    have hqi := @Metric.IsQuasiIsometricEmbedding.dist_le (X y) (V (μ y)) inferInstance
      (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb y) (hPiece y)
      (bbfExtRepPt hBBF y c₁) (bbfExtRepPt hBBF y c₂)
    change @Dist.dist _ (hconnΓ (μ y)).metricSpace.toDist
      (bbfExtImg μ hBBF pieceEmb y c₁) (bbfExtImg μ hBBF pieceEmb y c₂) ≤ _ at hqi
    rw [SimpleGraph.Connected.metricSpace_dist_eq] at hqi
    have hd_bbf : dist (bbfExtRepPt hBBF y c₁) (bbfExtRepPt hBBF y c₂) ≤
        bbfDist π y c₁.out.1 c₂.out.1 :=
      hBBF.dist_le_bbfDist c₁.out.2 c₂.out.2 (bbfExtRepPt_mem hBBF y c₁)
        (bbfExtRepPt_mem hBBF y c₂)
    have hsub := hBBF.bbfDist_sub_four_theta_le_bbfModDist c₁.out.2 c₂.out.2
    have hb := bbfExtScaleNat_bounds hL₀p hK (bbfModDist_nonneg θ π y c₁.out.1 c₂.out.1)
    have hO := four_L₀_theta_add_C₀_add_one_le_bbfExtOffset θ L₀ C₀
    simp only [bbfExtWeight, heq, ↓reduceIte, Nat.cast_add]
    nlinarith

/-- Induced raw BBF projection sets `strongBBFExtProj` inside the unit-edge metric graph of
`strongBBFExtGraph (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)`. -/
noncomputable def strongBBFExtProj {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (y x : ι) :
    Set (SimpleGraph.MetricGraph (strongBBFExtGraph
      (ord := bbfExtOrd θ π y)
      (w := bbfExtWeight θ K L₀ C₀ π y)
      (K' := bbfExtThresh θ K L₀ C₀)
      (R := bbfExtThresh θ K L₀ C₀ + 1)
      (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y))) :=
  by classical
  exact if h : x = y then
    {SimpleGraph.MetricGraph.vertIncl (.base (hconnΓ (μ y)).nonempty.some)}
  else
    {SimpleGraph.MetricGraph.vertIncl
      (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, h⟩))}

private lemma bbfExtThresh_ge_two {θ K L₀ C₀ : ℝ} (hθ : 0 < θ) (hL₀ : 1 ≤ L₀) :
    2 ≤ bbfExtThresh θ K L₀ C₀ := by
  have h4 := four_le_bbfExtOffset (C₀ := C₀) hθ hL₀
  dsimp only [bbfExtThresh]
  omega

/-- Connectivity of the extension graph `strongBBFExtGraph` attached to piece `y`. -/
theorem strongBBFExtGraph_connected {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    {Γ : ∀ m : M, SimpleGraph (V m)} (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (hL₀ : 1 ≤ L₀) (y : ι) :
    (strongBBFExtGraph (ord := bbfExtOrd θ π y) (w := bbfExtWeight θ K L₀ C₀ π y)
      (K' := bbfExtThresh θ K L₀ C₀) (R := bbfExtThresh θ K L₀ C₀ + 1)
      (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)).Connected :=
  connected_strongBBFExtGraph (hconnΓ (μ y)) _
    (by have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hBBF.theta_pos hL₀; omega)

/-- Self-projection evaluation `Metric.strongBBFExtProj` at `y = x`. -/
@[simp] theorem strongBBFExtProj_self {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (y : ι) :
    strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ y y =
      {SimpleGraph.MetricGraph.vertIncl (.base (hconnΓ (μ y)).nonempty.some)} := by
  dsimp only [strongBBFExtProj]
  simp only [↓reduceDIte]

/-- Off-diagonal evaluation of `Metric.strongBBFExtProj` for `x ≠ y`. -/
@[simp] theorem strongBBFExtProj_of_ne {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) {y x : ι} (hxy : x ≠ y) :
    strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ y x =
      {SimpleGraph.MetricGraph.vertIncl
        (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hxy⟩))} := by
  dsimp only [strongBBFExtProj]
  split_ifs with h
  · exact (hxy h).elim
  · rfl

private lemma bbfModDist_rep_eq {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    (θ : ℝ) (π : ∀ i : ι, ι → Set (X i)) {y x z : ι} (hx : x ≠ y) (hz : z ≠ y) :
    bbfModDist θ π y (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩).out.1
        (Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩).out.1 =
      bbfModDist θ π y x z := by
  let c₁ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩
  let c₂ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩
  have h1 : bbfModEqvOn θ π y x c₁.out.1 :=
    bbfModEqvOn_symm (Quotient.exact (Quotient.out_eq c₁))
  have h2 : bbfModEqvOn θ π y z c₂.out.1 :=
    bbfModEqvOn_symm (Quotient.exact (Quotient.out_eq c₂))
  exact (bbfModDist_congr_eqvOn hx c₁.out.2 hz c₂.out.2 h1 h2).symm

/-- Exact threshold equivalence for `Metric.bbfExtWeight`: the integer bridge weight between
classes `[x]_y` and `[z]_y` is at most `Metric.bbfExtThresh θ K L₀ C₀` if and only if
`Metric.bbfModDist θ π y x z ≤ K`. -/
theorem bbfExtWeight_le_thresh_iff {ι : Type u} {X : ι → Type v}
    [∀ i, PseudoMetricSpace (X i)] {θ K L₀ C₀ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hL₀ : 1 ≤ L₀)
    (π : ∀ i : ι, ι → Set (X i)) {y x z : ι} (hx : x ≠ y) (hz : z ≠ y) :
    bbfExtWeight θ K L₀ C₀ π y (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩)
        (Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩) ≤
      bbfExtThresh θ K L₀ C₀ ↔ bbfModDist θ π y x z ≤ K := by
  classical
  set c₁ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩
  set c₂ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩
  by_cases heq : c₁ = c₂
  · have heqv : bbfModEqvOn θ π y x z := Quotient.exact heq
    have hD0 : bbfModDist θ π y x z = 0 := by
      rw [bbfModDist_def]
      split_ifs with h
      · rfl
      · exact (h (Or.inr (Or.inr heqv))).elim
    have hw_le := bbfExtWeight_self_le (K := K) (C₀ := C₀) hθ hL₀ π y c₁
    exact iff_of_true (heq ▸ hw_le) (hD0 ▸ hK)
  · have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
    dsimp only [bbfExtWeight, bbfExtThresh]
    split_ifs
    rw [Nat.add_le_add_iff_right, bbfModDist_rep_eq θ π hx hz]
    exact bbfExtScaleNat_le_iff hL₀p hK (bbfModDist_nonneg θ π y x z)

private noncomputable abbrev strongBBFExtPM {ι : Type u} [Countable ι] {M : Type u}
    {V : M → Type u} (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (hL₀ : 1 ≤ L₀) (i : ι) :
    PseudoMetricSpace (SimpleGraph.MetricGraph (strongBBFExtGraph
      (ord := bbfExtOrd θ π i) (w := bbfExtWeight θ K L₀ C₀ π i)
      (K' := bbfExtThresh θ K L₀ C₀) (R := bbfExtThresh θ K L₀ C₀ + 1)
      (Γ (μ i)) (bbfExtImg μ hBBF pieceEmb i))) :=
  (SimpleGraph.MetricGraph.metricSpace
    (strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ i)).toPseudoMetricSpace

private lemma bbfDist_strongBBFExtProj_eq {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (hL₀ : 1 ≤ L₀) {y x z : ι}
    (hx : x ≠ y) (hz : z ≠ y) :
    @bbfDist ι _
      (fun i ↦ (SimpleGraph.MetricGraph.metricSpace
        (strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ i)).toPseudoMetricSpace)
      (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) y x z =
      (((strongBBFExtGraph (ord := bbfExtOrd θ π y) (w := bbfExtWeight θ K L₀ C₀ π y)
        (K' := bbfExtThresh θ K L₀ C₀) (R := bbfExtThresh θ K L₀ C₀ + 1)
        (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)).dist
          (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩))
          (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩)) : ℕ) : ℝ) := by
  let _ := strongBBFExtPM Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀
  let hconn' := strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ y
  rw [@bbfDist_def _ _ (strongBBFExtPM Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀),
    strongBBFExtProj_of_ne Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hx,
    strongBBFExtProj_of_ne Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hz,
    Set.singleton_union, Metric.diam_pair]
  exact SimpleGraph.MetricGraph.dist_vertIncl hconn' _ _

private lemma bbfDist_strongBBFExtProj_le_of_mod_le {ι : Type u} [Countable ι] {M : Type u}
    {V : M → Type u} (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (h50 : 50 * θ ≤ K) (hL₀ : 1 ≤ L₀)
    {y x z : ι} (hx : x ≠ y) (hz : z ≠ y) (hmod : bbfModDist θ π y x z ≤ 10 * θ) :
    @bbfDist ι _
      (fun i ↦ (SimpleGraph.MetricGraph.metricSpace
        (strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ i)).toPseudoMetricSpace)
      (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) y x z ≤
      10 * θ * L₀ + 1 + (bbfExtOffset θ L₀ C₀ : ℝ) := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hK : 0 ≤ K := by linarith
  have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
  rw [bbfDist_strongBBFExtProj_eq Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ hx hz]
  set c₁ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hx⟩
  set c₂ := Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hz⟩
  by_cases heq : c₁ = c₂
  · rw [heq, SimpleGraph.dist_self, Nat.cast_zero]
    positivity
  · have hle_K : bbfModDist θ π y x z ≤ K := hmod.trans (by linarith)
    have hw_le : bbfExtWeight θ K L₀ C₀ π y c₁ c₂ ≤ bbfExtThresh θ K L₀ C₀ :=
      (bbfExtWeight_le_thresh_iff hθ hK hL₀ π hx hz).mpr hle_K
    have hdist_nat := dist_vc_strongBBFExtGraph_le
      (ord := bbfExtOrd θ π y) (w := bbfExtWeight θ K L₀ C₀ π y)
      (K' := bbfExtThresh θ K L₀ C₀) (R := bbfExtThresh θ K L₀ C₀ + 1)
      (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y) (bbfExtOrd_injective θ π y)
      (two_le_bbfExtWeight hθ hL₀ π y) (bbfExtWeight_symm θ K L₀ C₀ π y) heq hw_le
    have hdist_real : ((strongBBFExtGraph (ord := bbfExtOrd θ π y)
        (w := bbfExtWeight θ K L₀ C₀ π y) (K' := bbfExtThresh θ K L₀ C₀)
        (R := bbfExtThresh θ K L₀ C₀ + 1) (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)).dist
          (.vc c₁) (.vc c₂) : ℝ) ≤
        (bbfExtWeight θ K L₀ C₀ π y c₁ c₂ : ℝ) := by exact_mod_cast hdist_nat
    have hb := bbfExtScaleNat_bounds hL₀p hK (bbfModDist_nonneg θ π y c₁.out.1 c₂.out.1)
    have hrep : bbfModDist θ π y c₁.out.1 c₂.out.1 = bbfModDist θ π y x z :=
      bbfModDist_rep_eq θ π hx hz
    have hw_eq : (bbfExtWeight θ K L₀ C₀ π y c₁ c₂ : ℝ) =
        (bbfExtScaleNat L₀ K (bbfModDist θ π y c₁.out.1 c₂.out.1) : ℝ) +
          (bbfExtOffset θ L₀ C₀ : ℝ) := by
      simp only [bbfExtWeight, heq, ↓reduceIte, Nat.cast_add]
    nlinarith

/-- The extended projection family `Metric.strongBBFExtProj` satisfies `Metric.IsBBFProjection` with
threshold `10 * θ * L₀ + 1 + offset`. -/
theorem isBBFProjection_strongBBFExtProj {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u}
    (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected) (μ : ι → M)
    {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (h50 : 50 * θ ≤ K) (hL₀ : 1 ≤ L₀) :
    @IsBBFProjection ι _
      (fun i ↦ (SimpleGraph.MetricGraph.metricSpace
        (strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ i)).toPseudoMetricSpace)
      (10 * θ * L₀ + 1 + (bbfExtOffset θ L₀ C₀ : ℝ))
      (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) := by
  have hθ : 0 < θ := hBBF.theta_pos
  have hθ'_pos : 0 < 10 * θ * L₀ + 1 + (bbfExtOffset θ L₀ C₀ : ℝ) := by positivity
  let _ := strongBBFExtPM Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀
  refine ⟨hθ'_pos, fun i j hij ↦ ?_, fun x y z hxy hyz hxz ↦ ?_, fun x z hxz ↦ ?_⟩
  · rw [strongBBFExtProj_of_ne Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hij.symm]
    refine ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton, ?_⟩
    rw [Metric.diam_singleton]
    exact hθ'_pos.le
  · have hD := hBBF.isStrongBBFDist_bbfModDist
    by_cases hgt : 10 * θ < bbfModDist θ π y x z
    · have hzero : bbfModDist θ π x y z = 0 := hD.eq_zero_of_gt hxy hyz hxz hgt
      have hle : bbfModDist θ π x y z ≤ 10 * θ := by rw [hzero]; positivity
      exact (min_le_right _ _).trans (bbfDist_strongBBFExtProj_le_of_mod_le Γ hconnΓ μ hBBF
        pieceEmb K L₀ C₀ h50 hL₀ hxy.symm hxz.symm hle)
    · push Not at hgt
      exact (min_le_left _ _).trans (bbfDist_strongBBFExtProj_le_of_mod_le Γ hconnΓ μ hBBF
        pieceEmb K L₀ C₀ h50 hL₀ hxy hyz.symm hgt)
  · have hD := hBBF.isStrongBBFDist_bbfModDist
    refine (hD.finite_large hxz).subset fun y ⟨hyx, hyz, hgt⟩ ↦ ⟨hyx, hyz, ?_⟩
    by_contra! hle
    have hbd := bbfDist_strongBBFExtProj_le_of_mod_le Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ h50 hL₀
      hyx.symm hyz.symm hle
    linarith

/-- Exact projection-graph equality: the raw projection graph of `Metric.strongBBFExtProj` at
threshold `K' = Metric.bbfExtThresh θ K L₀ C₀` coincides with
`Metric.strongProjectionGraph (Metric.bbfModDist θ π) K`. -/
theorem projectionGraph_strongBBFExtProj_eq {ι : Type u} [Countable ι] {M : Type u}
    {V : M → Type u} (Γ : ∀ m : M, SimpleGraph (V m)) (hconnΓ : ∀ m, (Γ m).Connected)
    (μ : ι → M) {X : ι → Type v} [∀ i, MetricSpace (X i)] {θ : ℝ}
    {π : ∀ i : ι, ι → Set (X i)} (hBBF : IsBBFProjection θ π)
    (pieceEmb : ∀ i : ι, X i → V (μ i)) (K L₀ C₀ : ℝ) (h50 : 50 * θ ≤ K) (hL₀ : 1 ≤ L₀)
    (hPiece : ∀ i : ι, @Metric.IsQuasiIsometricEmbedding (X i) (V (μ i)) inferInstance
      (hconnΓ (μ i)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb i)) :
    @projectionGraph ι _
      (fun i ↦ (SimpleGraph.MetricGraph.metricSpace
        (strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ i)).toPseudoMetricSpace)
      (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) (bbfExtThresh θ K L₀ C₀ : ℝ) =
      strongProjectionGraph (bbfModDist θ π) K := by
  have hθ : 0 < θ := hBBF.theta_pos
  have hK : 0 ≤ K := by linarith
  have hD := hBBF.isStrongBBFDist_bbfModDist
  let _ := strongBBFExtPM Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀
  ext x z
  rw [projectionGraph_adj_iff, hD.strongProjectionGraph_adj_iff]
  constructor
  · rintro ⟨hxz, hinter⟩
    refine ⟨hxz, fun y hyx hyz ↦ ?_⟩
    have hnot : ¬ (bbfExtThresh θ K L₀ C₀ : ℝ) < bbfDist
        (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) y x z := fun hgt ↦ by
      have hmem : y ∈ bbfInterval (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀)
          (bbfExtThresh θ K L₀ C₀ : ℝ) x z := ⟨hxz, hyx, hyz, hgt⟩
      rw [hinter] at hmem
      exact hmem
    have hle_real : bbfDist (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) y x z ≤
        (bbfExtThresh θ K L₀ C₀ : ℝ) := not_lt.mp hnot
    rw [bbfDist_strongBBFExtProj_eq Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ hyx.symm hyz.symm]
      at hle_real
    have hdist_nat : (strongBBFExtGraph (ord := bbfExtOrd θ π y)
        (w := bbfExtWeight θ K L₀ C₀ π y) (K' := bbfExtThresh θ K L₀ C₀)
        (R := bbfExtThresh θ K L₀ C₀ + 1) (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)).dist
          (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hyx.symm⟩))
          (.vc (Quotient.mk (bbfModEqvSetoid θ π y) ⟨z, hyz.symm⟩)) ≤
        bbfExtThresh θ K L₀ C₀ := by exact_mod_cast hle_real
    have hw_le := (dist_vc_strongBBFExtGraph_le_iff (hconnΓ (μ y))
      (bbfExtImg μ hBBF pieceEmb y) (bbfExtOrd_injective θ π y) le_rfl
      (two_le_bbfExtWeight hθ hL₀ π y) (bbfExtWeight_self_le hθ hL₀ π y)
      (bbfExtWeight_symm θ K L₀ C₀ π y) (bbfExtWeight_triangle hBBF hK hL₀ y)
      (dist_bbfExtImg_le_weight hconnΓ μ hBBF hK hL₀ hPiece y) _ _).mp hdist_nat
    exact (bbfExtWeight_le_thresh_iff hθ hK hL₀ π hyx.symm hyz.symm).mp hw_le
  · rintro ⟨hxz, hinter⟩
    refine ⟨hxz, Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
    rcases hy with ⟨-, hyx, hyz, hgt⟩
    have hle_K : bbfModDist θ π y x z ≤ K := hinter y hyx hyz
    have hw_le := (bbfExtWeight_le_thresh_iff (C₀ := C₀) hθ hK hL₀ π hyx.symm hyz.symm).mpr hle_K
    have hdist_nat := (dist_vc_strongBBFExtGraph_le_iff (hconnΓ (μ y))
      (bbfExtImg μ hBBF pieceEmb y) (bbfExtOrd_injective θ π y) le_rfl
      (two_le_bbfExtWeight hθ hL₀ π y) (bbfExtWeight_self_le hθ hL₀ π y)
      (bbfExtWeight_symm θ K L₀ C₀ π y) (bbfExtWeight_triangle hBBF hK hL₀ y)
      (dist_bbfExtImg_le_weight hconnΓ μ hBBF hK hL₀ hPiece y) _ _).mpr hw_le
    have hdist_real : bbfDist (strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀) y x z ≤
        (bbfExtThresh θ K L₀ C₀ : ℝ) := by
      rw [bbfDist_strongBBFExtProj_eq Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ hyx.symm hyz.symm]
      exact_mod_cast hdist_nat
    linarith

end ExtensionProj

/-! ### 2. Factor-Level Quasi-Isometric Embedding -/

section FactorBridge

universe u v

private lemma exists_strongPiece_anchor_le_half_L {ι : Type u} {X : ι → Type v}
    [∀ i, MetricSpace (X i)] {D : ι → ι → ι → ℝ} {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 < L) (z : StrongQuasiTreeOfSpaces D π K L) :
    ∃ (i : ι) (p : X i), dist z (StrongQuasiTreeOfSpaces.pieceIncl D π K L i p) ≤ L / 2 := by
  rcases StrongQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve hL.le z with
    ⟨i, p, rfl⟩ | ⟨i, j, hadj, p, hp, q, hq, s, hs, rfl⟩
  · refine ⟨i, p, ?_⟩
    have hle := StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := K) hL.le i p p
    rw [dist_self] at hle; linarith
  · by_cases hs' : s ≤ 1 / 2
    · refine ⟨i, p, ?_⟩
      rw [← StrongQuasiTreeOfSpaces.edgeCurve_zero hL.le hadj hp hq,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le hadj hp hq hs
          (left_mem_Icc.mpr zero_le_one), sub_zero, abs_of_nonneg hs.1]
      nlinarith
    · refine ⟨j, q, ?_⟩
      rw [← StrongQuasiTreeOfSpaces.edgeCurve_one hL.le hadj hp hq,
        StrongQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le hadj hp hq hs
          (right_mem_Icc.mpr zero_le_one), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      nlinarith

/-- **Strong-to-raw factor bridge**: every strong BBF quasi-tree of spaces
`Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist θ π) π K L` (`50 * θ ≤ K ≤ L`, countable `ι`)
quasi-isometrically embeds into a geodesic raw `Metric.QuasiTreeOfSpaces π' K' L'` whose pieces
`(X' i)_{i : ι}` are connected unit-edge metric graphs uniformly `(1, C₀')`-quasi-isometrically
retracting onto the same curve-graph models `(V (μ i), Γ (μ i))`. -/
theorem StrongQuasiTreeOfSpaces.exists_quasiTreeOfSpaces_isQuasiIsometricEmbedding
    {ι : Type u} [Countable ι] {M : Type u} {V : M → Type u} {Γ : ∀ m : M, SimpleGraph (V m)}
    (hconnΓ : ∀ m, (Γ m).Connected) {X : ι → Type v} [∀ i, MetricSpace (X i)]
    {π : ∀ i : ι, ι → Set (X i)} {θ K L : ℝ} (hBBF : IsBBFProjection θ π)
    (h50 : 50 * θ ≤ K) (hKL : K ≤ L)
    (hconn : (strongProjectionGraph (bbfModDist θ π) K).Connected)
    {L₀ C₀ : ℝ} (hL₀ : 1 ≤ L₀) (hC₀ : 0 ≤ C₀)
    {μ : ι → M} {pieceEmb : ∀ i : ι, X i → V (μ i)}
    (hPiece : ∀ i : ι, @Metric.IsQuasiIsometricEmbedding (X i) (V (μ i)) inferInstance
      (hconnΓ (μ i)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb i)) :
    ∃ (X' : ι → Type u) (instX' : ∀ i, MetricSpace (X' i))
      (π' : ∀ i : ι, ι → Set (X' i)) (θ' K' L' : ℝ)
      (hBBF' : @IsBBFProjection ι X' (fun i ↦ (instX' i).toPseudoMetricSpace) θ' π')
      (hconn' : (@projectionGraph ι X' (fun i ↦ (instX' i).toPseudoMetricSpace) π' K').Connected)
      (hL' : 0 < L'),
      0 < K' ∧
      @TauCeti.IsGeodesicSpace (@QuasiTreeOfSpaces ι X' instX' π' K' L')
        (@QuasiTreeOfSpaces.metricSpace ι X' instX' π' hBBF'.nonempty_proj K' hconn' L'
          hL').toPseudoMetricSpace ∧
      (∃ C₀' : ℝ, 0 ≤ C₀' ∧
        ∃ pieceEmb' : ∀ i : ι, X' i → V (μ i),
          ∀ i : ι, @Metric.IsQuasiIsometricEmbedding (X' i) (V (μ i))
            (instX' i).toPseudoMetricSpace
            (hconnΓ (μ i)).metricSpace.toPseudoMetricSpace 1 C₀' (pieceEmb' i)) ∧
      (∃ (L_q C_q : ℝ)
          (ψ : StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L →
            @QuasiTreeOfSpaces ι X' instX' π' K' L'),
        @Metric.IsQuasiIsometricEmbedding
          (StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L)
          (@QuasiTreeOfSpaces ι X' instX' π' K' L')
          (StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn
            (by linarith [hBBF.theta_pos])).toPseudoMetricSpace
          (@QuasiTreeOfSpaces.metricSpace ι X' instX' π' hBBF'.nonempty_proj K' hconn' L'
            hL').toPseudoMetricSpace
          L_q C_q ψ) := by
  classical
  have hθ : 0 < θ := hBBF.theta_pos
  have hK : 0 ≤ K := by linarith
  have hL : 0 < L := by linarith
  have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
  let G' : ∀ y : ι, SimpleGraph (StrongBBFExtVertex (V (μ y)) (Quotient (bbfModEqvSetoid θ π y))
      (bbfExtOrd θ π y) (bbfExtWeight θ K L₀ C₀ π y) (bbfExtThresh θ K L₀ C₀)
      (bbfExtThresh θ K L₀ C₀ + 1)) :=
    fun y ↦ strongBBFExtGraph (ord := bbfExtOrd θ π y) (w := bbfExtWeight θ K L₀ C₀ π y)
      (K' := bbfExtThresh θ K L₀ C₀) (R := bbfExtThresh θ K L₀ C₀ + 1)
      (Γ (μ y)) (bbfExtImg μ hBBF pieceEmb y)
  have hconnG' : ∀ y : ι, (G' y).Connected := fun y ↦
    strongBBFExtGraph_connected hconnΓ μ hBBF pieceEmb K L₀ C₀ hL₀ y
  let X' : ι → Type u := fun y ↦ SimpleGraph.MetricGraph (G' y)
  let instX' : ∀ y : ι, MetricSpace (X' y) :=
    fun y ↦ SimpleGraph.MetricGraph.metricSpace (hconnG' y)
  let π' : ∀ y : ι, ι → Set (X' y) := strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀
  let θ' : ℝ := 10 * θ * L₀ + 1 + (bbfExtOffset θ L₀ C₀ : ℝ)
  let K'_nat : ℕ := bbfExtThresh θ K L₀ C₀
  let R_nat : ℕ := K'_nat + 1
  have hBBF' : @IsBBFProjection ι X' (fun y ↦ (instX' y).toPseudoMetricSpace) θ' π' :=
    isBBFProjection_strongBBFExtProj Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ h50 hL₀
  have hgraph_eq : @projectionGraph ι X' (fun y ↦ (instX' y).toPseudoMetricSpace) π' (K'_nat : ℝ) =
      strongProjectionGraph (bbfModDist θ π) K :=
    projectionGraph_strongBBFExtProj_eq Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ h50 hL₀ hPiece
  have hconn' : (@projectionGraph ι X' (fun y ↦ (instX' y).toPseudoMetricSpace) π'
      (K'_nat : ℝ)).Connected := by
    rw [hgraph_eq]; exact hconn
  have hK'_pos : (0 : ℝ) < (K'_nat : ℝ) := by
    exact_mod_cast
      (show 0 < K'_nat by have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hθ hL₀; omega)
  let E : ℝ := (R_nat : ℝ) + L₀ * (2 * θ) + C₀
  have hE_nonneg : 0 ≤ E := by positivity
  let L'_nat : ℕ := Nat.ceil (L + L₀ * (C₀ + 2 * E)) + 1
  have hL'_nat_pos : 0 < L'_nat := Nat.succ_pos _
  have hL'_pos : (0 : ℝ) < (L'_nat : ℝ) := Nat.cast_pos.mpr hL'_nat_pos
  have hL'_bound : L + L₀ * (C₀ + 2 * E) ≤ L₀ * (L'_nat : ℝ) := by
    have h1 : L + L₀ * (C₀ + 2 * E) ≤ (L'_nat : ℝ) := by
      have hceil := Nat.le_ceil (L + L₀ * (C₀ + 2 * E))
      dsimp only [L'_nat]; push_cast; linarith
    exact h1.trans (le_mul_of_one_le_left (by positivity) hL₀)
  have hgeod' : @TauCeti.IsGeodesicSpace
      (@QuasiTreeOfSpaces ι X' instX' π' (K'_nat : ℝ) (L'_nat : ℝ))
      (@QuasiTreeOfSpaces.metricSpace ι X' instX' π' hBBF'.nonempty_proj (K'_nat : ℝ) hconn'
        (L'_nat : ℝ) hL'_pos).toPseudoMetricSpace :=
    Metric.QuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph hconnG' hBBF'.nonempty_proj
      (fun i j p hp ↦ by
        dsimp only [π', strongBBFExtProj] at hp
        split_ifs at hp <;> exact ⟨_, Set.mem_singleton_iff.mp hp⟩)
      hconn' hL'_nat_pos
  let C₀' : ℝ := 2 * ((K'_nat : ℝ) + (R_nat : ℝ)) + 1
  have hC₀' : 0 ≤ C₀' := by positivity
  let pieceEmb' : ∀ y : ι, X' y → V (μ y) := fun y ↦
    StrongBBFExtVertex.proj (bbfExtImg μ hBBF pieceEmb y) ∘
      SimpleGraph.MetricGraph.toVert (hconnG' y)
  have hPiece' : ∀ y : ι, @Metric.IsQuasiIsometricEmbedding (X' y) (V (μ y))
      (instX' y).toPseudoMetricSpace (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace 1 C₀'
      (pieceEmb' y) := fun y ↦ by
    have hR2 : 2 ≤ R_nat := by
      have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hθ hL₀; dsimp only [R_nat]; omega
    have hrough := isRoughIsometricEmbedding_strongBBFExtVertex_proj (ord := bbfExtOrd θ π y)
      (w := bbfExtWeight θ K L₀ C₀ π y) (K' := K'_nat) (R := R_nat) (hconnΓ (μ y))
      (bbfExtImg μ hBBF pieceEmb y) hR2
      (dist_bbfExtImg_le_weight hconnΓ μ hBBF hK hL₀ hPiece y)
    have hrough_qi := @Metric.IsRoughIsometricEmbedding.isQuasiIsometricEmbedding
      (StrongBBFExtVertex (V (μ y)) (Quotient (bbfModEqvSetoid θ π y)) (bbfExtOrd θ π y)
        (bbfExtWeight θ K L₀ C₀ π y) K'_nat R_nat)
      (V (μ y))
      (hconnG' y).metricSpace.toPseudoMetricSpace
      (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace
      (2 * ((K'_nat : ℝ) + (R_nat : ℝ)))
      (StrongBBFExtVertex.proj (bbfExtImg μ hBBF pieceEmb y))
      hrough
    have htoVert := SimpleGraph.MetricGraph.isQuasiIsometricEmbedding_toVert (hconnG' y)
    have hcomp := @Metric.IsQuasiIsometricEmbedding.comp (X' y)
      (StrongBBFExtVertex (V (μ y)) (Quotient (bbfModEqvSetoid θ π y)) (bbfExtOrd θ π y)
        (bbfExtWeight θ K L₀ C₀ π y) K'_nat R_nat)
      (V (μ y)) (instX' y).toPseudoMetricSpace (hconnG' y).metricSpace.toPseudoMetricSpace
      (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace 1 1 1 (2 * ((K'_nat : ℝ) + (R_nat : ℝ)))
      (StrongBBFExtVertex.proj (bbfExtImg μ hBBF pieceEmb y))
      (SimpleGraph.MetricGraph.toVert (hconnG' y))
      hrough_qi htoVert
    exact @Metric.IsQuasiIsometricEmbedding.mono (X' y) (V (μ y))
      (instX' y).toPseudoMetricSpace (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace
      (1 * 1) 1 (1 * 1 + 2 * ((K'_nat : ℝ) + (R_nat : ℝ))) C₀' (pieceEmb' y)
      hcomp (by norm_num) (by dsimp only [C₀']; linarith)
  let _ : ∀ y : ι, MetricSpace (X' y) := instX'
  let _ : MetricSpace (StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L) :=
    StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn hL
  let _ : MetricSpace (QuasiTreeOfSpaces π' (K'_nat : ℝ) (L'_nat : ℝ)) :=
    QuasiTreeOfSpaces.metricSpace hBBF'.nonempty_proj hconn' hL'_pos
  let f₀ : ∀ y : ι, X y → X' y := fun y p ↦
    SimpleGraph.MetricGraph.vertIncl (.base (pieceEmb y p))
  have hf₀_dist : ∀ (y : ι) (p q : X y),
      dist (f₀ y p) (f₀ y q) =
        @Dist.dist _ (hconnΓ (μ y)).metricSpace.toDist (pieceEmb y p) (pieceEmb y q) :=
    fun y p q ↦ by
    have hR2 : 2 ≤ R_nat := by
      have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hθ hL₀; dsimp only [R_nat]; omega
    change @Dist.dist _ (SimpleGraph.MetricGraph.metricSpace (hconnG' y)).toDist
      (SimpleGraph.MetricGraph.vertIncl (.base (pieceEmb y p)))
      (SimpleGraph.MetricGraph.vertIncl (.base (pieceEmb y q))) = _
    rw [SimpleGraph.MetricGraph.dist_vertIncl (hconnG' y),
      dist_base_strongBBFExtGraph (hconnΓ (μ y)) (bbfExtImg μ hBBF pieceEmb y) hR2
        (dist_bbfExtImg_le_weight hconnΓ μ hBBF hK hL₀ hPiece y),
      SimpleGraph.Connected.metricSpace_dist_eq]
  have hf₀_le : ∀ (y : ι) (p q : X y), dist (f₀ y p) (f₀ y q) ≤ L₀ * dist p q + C₀ := by
    intro y p q
    rw [hf₀_dist]
    exact @Metric.IsQuasiIsometricEmbedding.dist_le (X y) (V (μ y)) inferInstance
      (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb y) (hPiece y) p q
  have hle_f₀ : ∀ (y : ι) (p q : X y), dist p q ≤ L₀ * dist (f₀ y p) (f₀ y q) + L₀ * C₀ := by
    intro y p q
    have hlo := @Metric.IsQuasiIsometricEmbedding.le_dist (X y) (V (μ y)) inferInstance
      (hconnΓ (μ y)).metricSpace.toPseudoMetricSpace L₀ C₀ (pieceEmb y) (hPiece y) p q
    rw [← hf₀_dist] at hlo
    have hmul := mul_le_mul_of_nonneg_left hlo hL₀p.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hL₀p.ne', one_mul] at hmul
    linarith
  have hproj_upper : ∀ {y x : ι} (hxy : x ≠ y) (p : X y) (r : X y) (hr : r ∈ π y x)
      {q' : X' y} (hq' : q' ∈ π' y x),
      dist (f₀ y p) q' ≤ L₀ * dist p r + E := by
    intro y x hxy p r hr q' hq'
    dsimp only [π'] at hq'
    rw [strongBBFExtProj_of_ne Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hxy, Set.mem_singleton_iff] at hq'
    subst hq'
    set c := Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hxy⟩
    have hR2 : 2 ≤ R_nat := by
      have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hθ hL₀; dsimp only [R_nat]; omega
    let anchor : X' y := SimpleGraph.MetricGraph.vertIncl (.base (bbfExtImg μ hBBF pieceEmb y c))
    have htri := dist_triangle (f₀ y p) anchor
      (SimpleGraph.MetricGraph.vertIncl (.vc c))
    have h1 : dist (f₀ y p) anchor = dist (f₀ y p) (f₀ y (bbfExtRepPt hBBF y c)) := rfl
    have h2 : dist anchor (SimpleGraph.MetricGraph.vertIncl (.vc c)) ≤ (R_nat : ℝ) := by
      change @Dist.dist _ (SimpleGraph.MetricGraph.metricSpace (hconnG' y)).toDist
        (SimpleGraph.MetricGraph.vertIncl (.base (bbfExtImg μ hBBF pieceEmb y c)))
        (SimpleGraph.MetricGraph.vertIncl (.vc c)) ≤ (R_nat : ℝ)
      rw [SimpleGraph.MetricGraph.dist_vertIncl (hconnG' y), SimpleGraph.dist_comm]
      exact_mod_cast dist_vc_base_le_strongBBFExtGraph (ord := bbfExtOrd θ π y)
        (w := bbfExtWeight θ K L₀ C₀ π y) (K' := K'_nat) (R := R_nat) (Γ (μ y))
        (bbfExtImg μ hBBF pieceEmb y) hR2 c
    have heqv : bbfModEqvOn θ π y x c.out.1 :=
      bbfModEqvOn_symm (Quotient.exact (Quotient.out_eq c))
    have hrr : dist r (bbfExtRepPt hBBF y c) ≤ 2 * θ :=
      (hBBF.dist_le_bbfDist hxy c.out.2 hr (bbfExtRepPt_mem hBBF y c)).trans
        (hBBF.bbfDist_le_two_theta_of_bbfModEqvOn hxy heqv)
    have hpr : dist p (bbfExtRepPt hBBF y c) ≤ dist p r + 2 * θ :=
      (dist_triangle p r _).trans (by linarith)
    have hf1 := hf₀_le y p (bbfExtRepPt hBBF y c)
    rw [← h1] at hf1
    have hL0pr : L₀ * dist p (bbfExtRepPt hBBF y c) ≤ L₀ * (dist p r + 2 * θ) :=
      mul_le_mul_of_nonneg_left hpr hL₀p.le
    dsimp only [E]
    linarith
  have hproj_lower : ∀ {y x : ι} (hxy : x ≠ y) (p : X y) (r : X y) (hr : r ∈ π y x)
      {q' : X' y} (hq' : q' ∈ π' y x),
      dist p r ≤ L₀ * dist (f₀ y p) q' + L₀ * E := by
    intro y x hxy p r hr q' hq'
    dsimp only [π'] at hq'
    rw [strongBBFExtProj_of_ne Γ hconnΓ μ hBBF pieceEmb K L₀ C₀ hxy, Set.mem_singleton_iff] at hq'
    subst hq'
    set c := Quotient.mk (bbfModEqvSetoid θ π y) ⟨x, hxy⟩
    have hR2 : 2 ≤ R_nat := by
      have := bbfExtThresh_ge_two (K := K) (C₀ := C₀) hθ hL₀; dsimp only [R_nat]; omega
    let anchor : X' y := SimpleGraph.MetricGraph.vertIncl (.base (bbfExtImg μ hBBF pieceEmb y c))
    have htri := dist_triangle (f₀ y p)
      (SimpleGraph.MetricGraph.vertIncl (.vc c)) anchor
    have h2 : dist (SimpleGraph.MetricGraph.vertIncl (.vc c)) anchor ≤ (R_nat : ℝ) := by
      change @Dist.dist _ (SimpleGraph.MetricGraph.metricSpace (hconnG' y)).toDist
        (SimpleGraph.MetricGraph.vertIncl (.vc c))
        (SimpleGraph.MetricGraph.vertIncl (.base (bbfExtImg μ hBBF pieceEmb y c))) ≤ (R_nat : ℝ)
      rw [SimpleGraph.MetricGraph.dist_vertIncl (hconnG' y)]
      exact_mod_cast dist_vc_base_le_strongBBFExtGraph (ord := bbfExtOrd θ π y)
        (w := bbfExtWeight θ K L₀ C₀ π y) (K' := K'_nat) (R := R_nat) (Γ (μ y))
        (bbfExtImg μ hBBF pieceEmb y) hR2 c
    have hf1 := hle_f₀ y p (bbfExtRepPt hBBF y c)
    change dist p (bbfExtRepPt hBBF y c) ≤ L₀ * dist (f₀ y p) anchor + L₀ * C₀ at hf1
    have heqv : bbfModEqvOn θ π y x c.out.1 :=
      bbfModEqvOn_symm (Quotient.exact (Quotient.out_eq c))
    have hrr : dist (bbfExtRepPt hBBF y c) r ≤ 2 * θ := by
      rw [dist_comm]
      exact (hBBF.dist_le_bbfDist hxy c.out.2 hr (bbfExtRepPt_mem hBBF y c)).trans
        (hBBF.bbfDist_le_two_theta_of_bbfModEqvOn hxy heqv)
    have hpr : dist p r ≤ dist p (bbfExtRepPt hBBF y c) + 2 * θ :=
      (dist_triangle p (bbfExtRepPt hBBF y c) r).trans (by linarith)
    have h2th : 2 * θ ≤ L₀ * (L₀ * (2 * θ)) := by
      have hL0_sq : 1 ≤ L₀ * L₀ := one_le_mul_of_one_le_of_one_le hL₀ hL₀
      calc 2 * θ = 1 * (2 * θ) := (one_mul _).symm
        _ ≤ (L₀ * L₀) * (2 * θ) := mul_le_mul_of_nonneg_right hL0_sq (by positivity)
        _ = L₀ * (L₀ * (2 * θ)) := mul_assoc _ _ _
    have hL0a : L₀ * dist (f₀ y p) anchor ≤
        L₀ * (dist (f₀ y p) (SimpleGraph.MetricGraph.vertIncl (.vc c)) + (R_nat : ℝ)) :=
      mul_le_mul_of_nonneg_left (htri.trans (by linarith)) hL₀p.le
    dsimp only [E]
    nlinarith
  have hwalk_low : ∀ {u v : Σ j, X' j}
      (w : QuasiTreeOfSpaces.WalkChain π' (K'_nat : ℝ) u v)
      {k : ι} {q : X k} (hv : v = ⟨k, f₀ k q⟩) (b : X u.1),
      dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L u.1 b)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L k q) ≤
        L₀ * (dist u.2 (f₀ u.1 b) + w.cost (L'_nat : ℝ)) + L₀ * (C₀ + E) := by
    intro u v w
    induction w with
    | @single j p' q' =>
      intro k q hv b
      cases hv
      have hp_le := StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := bbfModDist θ π)
        (π := π) (K := K) hL.le j b q
      have htri : dist (f₀ j b) (f₀ j q) ≤ dist p' (f₀ j b) + dist p' (f₀ j q) := by
        rw [dist_comm p' (f₀ j b)]; exact dist_triangle _ _ _
      have hfb := hle_f₀ j b q
      have hmul : L₀ * dist (f₀ j b) (f₀ j q) ≤ L₀ * (dist p' (f₀ j b) + dist p' (f₀ j q)) :=
        mul_le_mul_of_nonneg_left htri hL₀p.le
      simp only [QuasiTreeOfSpaces.WalkChain.cost_single]
      nlinarith
    | @step j m p' a ha hadj b' hb v' rest ih =>
      intro k q hv b
      have hadjD : (strongProjectionGraph (bbfModDist θ π) K).Adj j m := by
        rwa [← hgraph_eq]
      obtain ⟨r_a, hra⟩ := hBBF.nonempty_proj hadjD.1
      obtain ⟨r_b, hrb⟩ := hBBF.nonempty_proj hadjD.1.symm
      have htri_S := dist_triangle4
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j b)
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j r_a)
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L m r_b)
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L k q)
      have h1 : dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j b)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j r_a) ≤
          L₀ * (dist p' (f₀ j b) + dist p' a) + L₀ * E := by
        have h1a := StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := bbfModDist θ π)
          (π := π) (K := K) hL.le j b r_a
        have h1b := hproj_lower hadjD.1.symm b r_a hra ha
        have h1c : dist (f₀ j b) a ≤ dist p' (f₀ j b) + dist p' a := by
          rw [dist_comm p' (f₀ j b)]; exact dist_triangle _ _ _
        have h1d : L₀ * dist (f₀ j b) a ≤ L₀ * (dist p' (f₀ j b) + dist p' a) :=
          mul_le_mul_of_nonneg_left h1c hL₀p.le
        linarith
      have h2 : dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j r_a)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L m r_b) = L :=
        StrongQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL.le hadjD hra hrb
      have h3 := ih hv r_b
      have hb'_le : dist b' (f₀ m r_b) ≤ E := by
        rw [dist_comm]
        simpa [dist_self] using hproj_upper hadjD.1 r_b r_b hrb hb
      have h3' : dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L m r_b)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L k q) ≤
          L₀ * (E + rest.cost (L'_nat : ℝ)) + L₀ * (C₀ + E) :=
        h3.trans (by nlinarith)
      simp only [QuasiTreeOfSpaces.WalkChain.cost_step]
      nlinarith
  have hpiece_low : ∀ (i j : ι) (p : X i) (q : X j),
      dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) ≤
        L₀ * dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) j (f₀ j q)) +
        L₀ * (C₀ + E) := by
    intro i j p q
    have hgoal : dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) - L₀ * (C₀ + E) ≤
        L₀ * dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) j (f₀ j q)) := by
      have hdiv : (dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
            (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) -
            L₀ * (C₀ + E)) / L₀ ≤
          dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
            (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) j (f₀ j q)) := by
        refine QuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain hBBF'.nonempty_proj hconn'
          fun w ↦ ?_
        have hw := hwalk_low w rfl p
        rw [dist_self, zero_add] at hw
        exact (div_le_iff₀ hL₀p).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hL₀p.le
      rwa [mul_div_cancel₀ _ hL₀p.ne'] at hmul
    linarith
  let L_up : ℝ := max L₀ (((L'_nat : ℝ) + 2 * E) / L)
  have hL_le : L₀ ≤ L_up := le_max_left _ _
  have hL_up_one : 1 ≤ L_up := hL₀.trans hL_le
  have hL_up_pos : 0 < L_up := zero_lt_one.trans_le hL_up_one
  have hL_up_mul : (L'_nat : ℝ) + 2 * E ≤ L_up * L := by
    have hle := le_max_right L₀ (((L'_nat : ℝ) + 2 * E) / L)
    exact (div_le_iff₀ hL).mp hle
  have hwalk_up : ∀ {u v : Σ i, X i}
      (w : StrongQuasiTreeOfSpaces.WalkChain (bbfModDist θ π) π K u v),
      dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) u.1 (f₀ u.1 u.2))
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) v.1 (f₀ v.1 v.2)) ≤
        L_up * w.cost L + E := by
    intro u v w
    induction w with
    | @single i p q =>
      have hp_le := QuasiTreeOfSpaces.pieceIncl_dist_le (π := π') (K := (K'_nat : ℝ)) hL'_pos.le
        i (f₀ i p) (f₀ i q)
      have hf := hf₀_le i p q
      have hmul : L₀ * dist p q ≤ L_up * dist p q :=
        mul_le_mul_of_nonneg_right hL_le dist_nonneg
      simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_single]
      have hR_nn : (0 : ℝ) ≤ (R_nat : ℝ) := Nat.cast_nonneg _
      have hth_nn : 0 ≤ L₀ * (2 * θ) := by positivity
      dsimp only [E]
      linarith
    | @step i m p a ha hadj b hb v rest ih =>
      have hadj' : (@projectionGraph ι X' (fun y ↦ (instX' y).toPseudoMetricSpace) π'
          (K'_nat : ℝ)).Adj i m := by
        rwa [hgraph_eq]
      obtain ⟨a', ha'⟩ := hBBF'.nonempty_proj hadj'.1
      obtain ⟨b', hb'⟩ := hBBF'.nonempty_proj hadj'.1.symm
      have htri1 := dist_triangle
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i a')
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) v.1 (f₀ v.1 v.2))
      have htri2 := dist_triangle4
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i a')
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) m b')
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) m (f₀ m b))
        (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) v.1 (f₀ v.1 v.2))
      have h1 : dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i a') ≤
          L_up * dist p a + E := by
        have h1a := QuasiTreeOfSpaces.pieceIncl_dist_le (π := π') (K := (K'_nat : ℝ)) hL'_pos.le
          i (f₀ i p) a'
        have h1b := hproj_upper hadj.1.symm p a ha ha'
        have h1c : L₀ * dist p a ≤ L_up * dist p a :=
          mul_le_mul_of_nonneg_right hL_le dist_nonneg
        linarith
      have h2 : dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i a')
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) m b') = (L'_nat : ℝ) :=
        QuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL'_pos.le hadj' ha' hb'
      have h3 : dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) m b')
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) m (f₀ m b)) ≤ E := by
        rw [dist_comm]
        have h3a := QuasiTreeOfSpaces.pieceIncl_dist_le (π := π') (K := (K'_nat : ℝ)) hL'_pos.le
          m (f₀ m b) b'
        have h3b := hproj_upper hadj.1 b b hb hb'
        rw [dist_self, mul_zero, zero_add] at h3b
        exact h3a.trans h3b
      simp only [StrongQuasiTreeOfSpaces.WalkChain.cost_step]
      nlinarith
  have hpiece_up : ∀ (i j : ι) (p : X i) (q : X j),
      dist (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) i (f₀ i p))
          (QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) j (f₀ j q)) ≤
        L_up * dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) + E := by
    intro i j p q
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨w, hw⟩ := StrongQuasiTreeOfSpaces.exists_walkChain_cost_lt hBBF.nonempty_proj hconn
      (show dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) <
        dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L i p)
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L j q) + ε / L_up by
        linarith [div_pos hε hL_up_pos])
    have hw_up := hwalk_up w
    have hmul := mul_lt_mul_of_pos_left hw hL_up_pos
    rw [mul_add, mul_div_cancel₀ _ hL_up_pos.ne'] at hmul
    linarith
  let ancIdx : StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L → ι := fun z ↦
    (exists_strongPiece_anchor_le_half_L hL z).choose
  let ancPt : ∀ z : StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L, X (ancIdx z) := fun z ↦
    (exists_strongPiece_anchor_le_half_L hL z).choose_spec.choose
  have hanc : ∀ z : StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L,
      dist z (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (ancIdx z) (ancPt z)) ≤
        L / 2 := fun z ↦
    (exists_strongPiece_anchor_le_half_L hL z).choose_spec.choose_spec
  let ψ : StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L →
      @QuasiTreeOfSpaces ι X' instX' π' (K'_nat : ℝ) (L'_nat : ℝ) := fun z ↦
    QuasiTreeOfSpaces.pieceIncl π' (K'_nat : ℝ) (L'_nat : ℝ) (ancIdx z) (f₀ (ancIdx z) (ancPt z))
  let C_q : ℝ := L_up * L + (C₀ + E)
  have hψ : @Metric.IsQuasiIsometricEmbedding
      (StrongQuasiTreeOfSpaces (bbfModDist θ π) π K L)
      (@QuasiTreeOfSpaces ι X' instX' π' (K'_nat : ℝ) (L'_nat : ℝ))
      (StrongQuasiTreeOfSpaces.metricSpace hBBF.nonempty_proj hconn hL).toPseudoMetricSpace
      (@QuasiTreeOfSpaces.metricSpace ι X' instX' π' hBBF'.nonempty_proj (K'_nat : ℝ) hconn'
        (L'_nat : ℝ) hL'_pos).toPseudoMetricSpace
      L_up C_q ψ := by
    rw [Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨hL_up_one, by positivity, fun z₁ z₂ ↦ ?_⟩
    have ha₁ := hanc z₁
    have ha₂ := hanc z₂
    have htri_a : dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₁) (ancPt z₁))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₂) (ancPt z₂)) ≤ dist z₁ z₂ + L := by
      have ht := dist_triangle4
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (ancIdx z₁) (ancPt z₁)) z₁ z₂
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (ancIdx z₂) (ancPt z₂))
      rw [dist_comm (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
        (ancIdx z₁) (ancPt z₁)) z₁] at ht
      linarith
    have htri_b : dist z₁ z₂ ≤ dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₁) (ancPt z₁))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₂) (ancPt z₂)) + L := by
      have ht := dist_triangle4 z₁
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (ancIdx z₁) (ancPt z₁))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L (ancIdx z₂) (ancPt z₂)) z₂
      rw [dist_comm (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
        (ancIdx z₂) (ancPt z₂)) z₂] at ht
      linarith
    have hup := hpiece_up (ancIdx z₁) (ancIdx z₂) (ancPt z₁) (ancPt z₂)
    have hlow := hpiece_low (ancIdx z₁) (ancIdx z₂) (ancPt z₁) (ancPt z₂)
    have hL₀_up : L₀ * dist (ψ z₁) (ψ z₂) ≤ L_up * dist (ψ z₁) (ψ z₂) :=
      mul_le_mul_of_nonneg_right hL_le dist_nonneg
    have hL₀C : L₀ * (C₀ + E) ≤ L_up * (C₀ + E) :=
      mul_le_mul_of_nonneg_right hL_le (by positivity)
    have hinv_le : L_up⁻¹ * L ≤ L_up * L := by
      have hinv1 : L_up⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_up_one
      nlinarith
    have hinv_low : L_up⁻¹ * dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₁) (ancPt z₁))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₂) (ancPt z₂)) ≤ dist (ψ z₁) (ψ z₂) + (C₀ + E) := by
      have hmul : L_up⁻¹ * dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
            (ancIdx z₁) (ancPt z₁))
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
            (ancIdx z₂) (ancPt z₂)) ≤ L_up⁻¹ * (L_up * (dist (ψ z₁) (ψ z₂) + (C₀ + E))) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hL_up_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hL_up_pos.ne', one_mul] at hmul
    have hinv_z : L_up⁻¹ * dist z₁ z₂ ≤
        L_up⁻¹ * dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₁) (ancPt z₁))
        (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
          (ancIdx z₂) (ancPt z₂)) + L_up⁻¹ * L := by
      have hmul := mul_le_mul_of_nonneg_left htri_b (inv_nonneg.mpr hL_up_pos.le)
      rwa [mul_add] at hmul
    refine ⟨?_, ?_⟩
    · dsimp only [C_q]; linarith
    · have hL_up_a : L_up * dist (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
            (ancIdx z₁) (ancPt z₁))
          (StrongQuasiTreeOfSpaces.pieceIncl (bbfModDist θ π) π K L
            (ancIdx z₂) (ancPt z₂)) ≤ L_up * (dist z₁ z₂ + L) :=
        mul_le_mul_of_nonneg_left htri_a hL_up_pos.le
      dsimp only [C_q]
      linarith
  exact ⟨X', instX', π', θ', (K'_nat : ℝ), (L'_nat : ℝ), hBBF', hconn', hL'_pos, hK'_pos,
    hgeod', ⟨C₀', hC₀', pieceEmb', hPiece'⟩, L_up, C_q, ψ, hψ⟩

end FactorBridge

end Metric

/-! ### 3. Blowup-Level Strong-to-Raw Bridge -/

namespace Group

section BlowupBridge

universe u

private lemma isQuasiIsometricEmbedding_pi_of_componentwise {A : Type*} [Fintype A]
    {Y Z : A → Type*} [∀ a, PseudoMetricSpace (Y a)] [∀ a, PseudoMetricSpace (Z a)]
    {L C : A → ℝ} {ψ : ∀ a : A, Y a → Z a}
    (hψ : ∀ a : A, Metric.IsQuasiIsometricEmbedding (L a) (C a) (ψ a)) :
    Metric.IsQuasiIsometricEmbedding (1 + ∑ a : A, L a) (∑ a : A, C a)
      (fun (y : ∀ a, Y a) a ↦ ψ a (y a)) := by
  have hL_ge : ∀ a : A, 1 ≤ L a := fun a ↦ (hψ a).one_le
  have hL_nn : ∀ a : A, 0 ≤ L a := fun a ↦ zero_le_one.trans (hL_ge a)
  have hC_nn : ∀ a : A, 0 ≤ C a := fun a ↦ (hψ a).nonneg
  let L_pi : ℝ := 1 + ∑ a : A, L a
  let C_pi : ℝ := ∑ a : A, C a
  have hL_pi_ge : 1 ≤ L_pi :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hL_nn a)
  have hL_pi_pos : 0 < L_pi := zero_lt_one.trans_le hL_pi_ge
  have hC_pi_nn : 0 ≤ C_pi := Finset.sum_nonneg fun a _ ↦ hC_nn a
  rw [Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨hL_pi_ge, hC_pi_nn, fun y₁ y₂ ↦ ?_⟩
  have hL_le : ∀ a : A, L a ≤ L_pi := fun a ↦
    (Finset.single_le_sum (fun b _ ↦ hL_nn b) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hC_le : ∀ a : A, C a ≤ C_pi := fun a ↦
    Finset.single_le_sum (fun b _ ↦ hC_nn b) (Finset.mem_univ a)
  refine ⟨?_, ?_⟩
  · have hpi_lo : dist y₁ y₂ ≤
        L_pi * dist (fun a ↦ ψ a (y₁ a)) (fun a ↦ ψ a (y₂ a)) + L_pi * C_pi := by
      refine (dist_pi_le_iff
        (add_nonneg (mul_nonneg hL_pi_pos.le dist_nonneg) (mul_nonneg hL_pi_pos.le hC_pi_nn))).mpr
        fun a ↦ ?_
      have hlo := (hψ a).le_dist (y₁ a) (y₂ a)
      have hmul := mul_le_mul_of_nonneg_left hlo (hψ a).pos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (hψ a).pos.ne', one_mul] at hmul
      have hd_a : dist (ψ a (y₁ a)) (ψ a (y₂ a)) ≤
          dist (fun b ↦ ψ b (y₁ b)) (fun b ↦ ψ b (y₂ b)) :=
        dist_le_pi_dist (fun b ↦ ψ b (y₁ b)) (fun b ↦ ψ b (y₂ b)) a
      have hL_mul : L a * dist (ψ a (y₁ a)) (ψ a (y₂ a)) ≤
          L_pi * dist (fun b ↦ ψ b (y₁ b)) (fun b ↦ ψ b (y₂ b)) :=
        mul_le_mul (hL_le a) hd_a dist_nonneg hL_pi_pos.le
      have hC_mul : L a * C a ≤ L_pi * C_pi :=
        mul_le_mul (hL_le a) (hC_le a) (hC_nn a) hL_pi_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpi_lo (inv_nonneg.mpr hL_pi_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL_pi_pos.ne', one_mul,
      ← mul_assoc, inv_mul_cancel₀ hL_pi_pos.ne', one_mul] at hmul
    linarith
  · refine (dist_pi_le_iff (add_nonneg (mul_nonneg hL_pi_pos.le dist_nonneg) hC_pi_nn)).mpr
      fun a ↦ ?_
    have hup := (hψ a).dist_le (y₁ a) (y₂ a)
    have hd_a : dist (y₁ a) (y₂ a) ≤ dist y₁ y₂ := dist_le_pi_dist y₁ y₂ a
    have hL_mul : L a * dist (y₁ a) (y₂ a) ≤ L_pi * dist y₁ y₂ :=
      mul_le_mul (hL_le a) hd_a dist_nonneg hL_pi_pos.le
    linarith [hC_le a]

/-- **Blowup-level strong-to-raw bridge**: every strong BBF subsurface blowup
`Group.IsStrongBBFSubsurfaceBlowup` yields `Group.AdmitsBBFSubsurfaceBlowup.{u}` under standard
Lean axioms, preserving the generating set `S`. -/
theorem IsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup {G : Type u} [Group G]
    {M : Type u} {V : M → Type u} {A : Type u} [Fintype A]
    {I : A → Type u} {X : ∀ a, I a → Type u} [∀ a i, MetricSpace (X a i)]
    {S : Set G} {Γ : ∀ m : M, SimpleGraph (V m)} {π : ∀ a (i : I a), I a → Set (X a i)}
    {θ K L : A → ℝ} {L₀ C₀ : ℝ} {μ : ∀ a, I a → M}
    {pieceEmb : ∀ a (i : I a), X a i → V (μ a i)}
    {Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a)}
    (hBlowup : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    AdmitsBBFSubsurfaceBlowup.{u} S := by
  classical
  have hconnΓ : ∀ m : M, (Γ m).Connected := fun m ↦ (hBlowup.isSubsurfaceCurveGraph m).connected
  have hfac : ∀ a : A,
      ∃ (X' : I a → Type u) (instX' : ∀ i, MetricSpace (X' i))
        (π' : ∀ i : I a, I a → Set (X' i)) (θ' K' L' : ℝ)
        (hBBF' : @Metric.IsBBFProjection (I a) X'
          (fun i ↦ (instX' i).toPseudoMetricSpace) θ' π')
        (hconn' : (@Metric.projectionGraph (I a) X'
          (fun i ↦ (instX' i).toPseudoMetricSpace) π' K').Connected)
        (hL' : 0 < L'),
        0 < K' ∧
        @TauCeti.IsGeodesicSpace (@Metric.QuasiTreeOfSpaces (I a) X' instX' π' K' L')
          (@Metric.QuasiTreeOfSpaces.metricSpace (I a) X' instX' π' hBBF'.nonempty_proj K'
            hconn' L' hL').toPseudoMetricSpace ∧
        (∃ C₀' : ℝ, 0 ≤ C₀' ∧
          ∃ pieceEmb' : ∀ i : I a, X' i → V (μ a i),
            ∀ i : I a, @Metric.IsQuasiIsometricEmbedding (X' i) (V (μ a i))
              (instX' i).toPseudoMetricSpace
              (hconnΓ (μ a i)).metricSpace.toPseudoMetricSpace 1 C₀' (pieceEmb' i)) ∧
        (∃ (L_q C_q : ℝ)
            (ψ : Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
                (π a) (K a) (L a) →
              @Metric.QuasiTreeOfSpaces (I a) X' instX' π' K' L'),
          @Metric.IsQuasiIsometricEmbedding
            (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
              (π a) (K a) (L a))
            (@Metric.QuasiTreeOfSpaces (I a) X' instX' π' K' L')
            (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBlowup.isBBFProjection a).nonempty_proj
              (hBlowup.connected_strongProjectionGraph a) (hBlowup.L_pos a)).toPseudoMetricSpace
            (@Metric.QuasiTreeOfSpaces.metricSpace (I a) X' instX' π' hBBF'.nonempty_proj K'
              hconn' L' hL').toPseudoMetricSpace
            L_q C_q ψ) := fun a ↦ by
    have : Countable (I a) := hBlowup.countable_index a
    exact Metric.StrongQuasiTreeOfSpaces.exists_quasiTreeOfSpaces_isQuasiIsometricEmbedding
      hconnΓ (hBlowup.isBBFProjection a) (hBlowup.fifty_theta_le_K a)
      (hBlowup.K_le_L a) (hBlowup.connected_strongProjectionGraph a)
      hBlowup.one_le_L₀ hBlowup.C₀_nonneg (hBlowup.isQuasiIsometricEmbedding_piece a)
  choose X' instX' π' θ' K' L' hBBF' hconn' hL' hK' hGeo' hP' hQ' using hfac
  let C₀_a : A → ℝ := fun a ↦ (hP' a).choose
  let hC₀_a : ∀ a, 0 ≤ C₀_a a := fun a ↦ (hP' a).choose_spec.1
  let pieceEmb' : ∀ a (i : I a), X' a i → V (μ a i) := fun a ↦ (hP' a).choose_spec.2.choose
  let hPiece_a : ∀ a i, @Metric.IsQuasiIsometricEmbedding (X' a i) (V (μ a i))
      (instX' a i).toPseudoMetricSpace
      (hconnΓ (μ a i)).metricSpace.toPseudoMetricSpace 1 (C₀_a a) (pieceEmb' a i) :=
    fun a ↦ (hP' a).choose_spec.2.choose_spec
  let C₀' : ℝ := ∑ a : A, C₀_a a
  have hC₀' : 0 ≤ C₀' := Finset.sum_nonneg fun a _ ↦ hC₀_a a
  have hPiece' : ∀ a i, @Metric.IsQuasiIsometricEmbedding (X' a i) (V (μ a i))
      (instX' a i).toPseudoMetricSpace
      (hBlowup.isSubsurfaceCurveGraph (μ a i)).connected.metricSpace.toPseudoMetricSpace
      1 C₀' (pieceEmb' a i) := fun a i ↦
    @Metric.IsQuasiIsometricEmbedding.mono (X' a i) (V (μ a i)) (instX' a i).toPseudoMetricSpace
      (hconnΓ (μ a i)).metricSpace.toPseudoMetricSpace 1 1 (C₀_a a) C₀' (pieceEmb' a i)
      (hPiece_a a i) le_rfl (Finset.single_le_sum (fun b _ ↦ hC₀_a b) (Finset.mem_univ a))
  let L_a : A → ℝ := fun a ↦ (hQ' a).choose
  let C_a : A → ℝ := fun a ↦ (hQ' a).choose_spec.choose
  let ψ : ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a) → @Metric.QuasiTreeOfSpaces (I a) (X' a) (instX' a) (π' a)
      (K' a) (L' a) := fun a ↦ (hQ' a).choose_spec.choose_spec.choose
  have hψ : ∀ a : A, @Metric.IsQuasiIsometricEmbedding
      (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
      (@Metric.QuasiTreeOfSpaces (I a) (X' a) (instX' a) (π' a) (K' a) (L' a))
      (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBlowup.isBBFProjection a).nonempty_proj
        (hBlowup.connected_strongProjectionGraph a) (hBlowup.L_pos a)).toPseudoMetricSpace
      (@Metric.QuasiTreeOfSpaces.metricSpace (I a) (X' a) (instX' a) (π' a) (hBBF' a).nonempty_proj
        (K' a) (hconn' a) (L' a) (hL' a)).toPseudoMetricSpace
      (L_a a) (C_a a) (ψ a) := fun a ↦ (hQ' a).choose_spec.choose_spec.choose_spec
  let instPM_S : ∀ a : A, PseudoMetricSpace
      (Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) :=
    fun a ↦ (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBlowup.isBBFProjection a).nonempty_proj
      (hBlowup.connected_strongProjectionGraph a) (hBlowup.L_pos a)).toPseudoMetricSpace
  let instPM_R : ∀ a : A, PseudoMetricSpace
      (@Metric.QuasiTreeOfSpaces (I a) (X' a) (instX' a) (π' a) (K' a) (L' a)) :=
    fun a ↦ (@Metric.QuasiTreeOfSpaces.metricSpace (I a) (X' a) (instX' a) (π' a)
      (hBBF' a).nonempty_proj (K' a) (hconn' a) (L' a) (hL' a)).toPseudoMetricSpace
  let hpi := isQuasiIsometricEmbedding_pi_of_componentwise (L := L_a) (C := C_a) (ψ := ψ)
    (fun a ↦ hψ a)
  obtain ⟨L_G, C_G, hΦ⟩ := hBlowup.exists_isQuasiIsometricEmbedding_group
  let Φ' : G → ∀ a : A, @Metric.QuasiTreeOfSpaces (I a) (X' a) (instX' a) (π' a) (K' a) (L' a) :=
    (fun z a ↦ ψ a (z a)) ∘ Φ
  have hΦ' := @Metric.IsQuasiIsometricEmbedding.comp G
    (∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a))
    (∀ a : A, @Metric.QuasiTreeOfSpaces (I a) (X' a) (instX' a) (π' a) (K' a) (L' a))
    (wordMetricSpace hBlowup.closure_eq_top).toPseudoMetricSpace
    (@pseudoMetricSpacePi A _ _ instPM_S) (@pseudoMetricSpacePi A _ _ instPM_R)
    L_G C_G (1 + ∑ a : A, L_a a) (∑ a : A, C_a a) (fun z a ↦ ψ a (z a)) Φ hpi hΦ
  exact ⟨M, V, Γ, A, ‹Fintype A›, I, X', instX', π', θ', K', L', 1, C₀', μ, pieceEmb', Φ',
    hBlowup.finite_gen, hBlowup.finite_model, hBlowup.countable_index,
    hBlowup.closure_eq_top, hBlowup.isSubsurfaceCurveGraph, hBBF', hK', hL', hconn',
    hGeo', le_rfl, hC₀', hPiece', _, _, hΦ'⟩

/-- Every group admitting a strong BBF subsurface blowup admits a raw BBF subsurface blowup under
standard Lean axioms. -/
theorem AdmitsStrongBBFSubsurfaceBlowup.admitsBBFSubsurfaceBlowup {G : Type u} [Group G]
    {S : Set G} (h : AdmitsStrongBBFSubsurfaceBlowup.{u} S) :
    AdmitsBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, hB⟩ := h
  let _ := instFinA; let _ := instX
  exact hB.admitsBBFSubsurfaceBlowup

end BlowupBridge

end Group
