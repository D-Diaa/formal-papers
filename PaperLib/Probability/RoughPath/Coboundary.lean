module

public import PaperLib.Topology.ConstrainedRoughPaths.Control
public import Mathlib.Analysis.Convex.Basic

/-!
# Simplex Coboundaries, Partition Coarsening, and Dyadic Cauchy Bounds

Two-parameter germs, three-point simplex coboundaries, chordal increments, ordered and Chasles
additivity on subsets, Riemann-type partition germ sums, dyadic grid interpolation and refinement
sums, the Young–Lê greedy partition coarsening bound under superadditive controls, block-wise
partition refinement estimates, and geometric dyadic Cauchy bounds on convex intervals.

## Main declarations

- `RoughPath.germCoboundary`, `RoughPath.chordalIncrement`: three-point simplex coboundary
  $(\delta \Xi)(s, u, t) = \Xi(s, t) - \Xi(s, u) - \Xi(u, t)$ and chordal increment
  $(\delta_1 f)(s, t) = f(t) - f(s)$, with linearity and exactness $\delta(\delta_1 f) = 0$.
- `RoughPath.IsOrderedAdditiveOn`, `RoughPath.IsChaslesAdditiveOn`: additivity across ordered
  triples $s \le u \le t$ in $S$ versus all triples in $S$, characterized on linear orders via
  endpoint antisymmetry (`RoughPath.isChaslesAdditiveOn_iff_isOrderedAdditiveOn_and_swap`).
- `RoughPath.partitionGermSum`, `RoughPath.dyadicInterpNode`, `RoughPath.dyadicGermSum`: Riemann
  partition germ sums $\mathcal{S}(\Xi, \pi)$ and level-$n$ dyadic refinement sums
  $\mathcal{D}_n \Xi(s, t)$, with midpoint splitting and coboundary telescoping.
- `RoughPath.sewingConst`, `RoughPath.norm_partitionGermSum_sub_le_of_control`,
  `RoughPath.norm_partitionGermSum_refinement_sub_le`,
  `RoughPath.norm_dyadicGermSum_sub_succ_le_rpow`, `RoughPath.norm_dyadicGermSum_sub_le_rpow`:
  explicit sewing constant $C_{\mathrm{sew}}(\theta) = 1 + 2 / (1 - 2^{1 - \theta})$, greedy
  coarsening, block refinement bounds, and sharper dyadic geometric Cauchy bounds.
- `RoughPath.continuous_timeControl`: global continuity of the Euclidean time control
  `RoughPath.timeControl` on $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section
open scoped NNReal

namespace RoughPath

section CoboundaryAndAdditivity
variable {T G : Type*} [AddCommGroup G]
/-- Three-point simplex coboundary $(\delta \Xi)(s, u, t) = \Xi(s, t) - \Xi(s, u) - \Xi(u, t)$. -/
def germCoboundary (Ξ : T × T → G) (sut : T × T × T) : G :=
  Ξ (sut.1, sut.2.2) - Ξ (sut.1, sut.2.1) - Ξ (sut.2.1, sut.2.2)

/-- Explicit equational unfolding of `RoughPath.germCoboundary`. -/
theorem germCoboundary_def (Ξ : T × T → G) : germCoboundary Ξ =
    fun sut ↦ Ξ (sut.1, sut.2.2) - Ξ (sut.1, sut.2.1) - Ξ (sut.2.1, sut.2.2) := rfl

/-- Pointwise evaluation of `RoughPath.germCoboundary`. -/
@[simp, grind =] theorem germCoboundary_apply (Ξ : T × T → G) (sut : T × T × T) :
    germCoboundary Ξ sut = Ξ (sut.1, sut.2.2) - Ξ (sut.1, sut.2.1) - Ξ (sut.2.1, sut.2.2) := rfl

/-- The simplex coboundary of the zero germ vanishes. -/
@[simp, grind =] theorem germCoboundary_zero : germCoboundary (0 : T × T → G) = 0 := by ext; simp

/-- Additivity of `RoughPath.germCoboundary` in the germ. -/
theorem germCoboundary_add (Ξ₁ Ξ₂ : T × T → G) :
    germCoboundary (Ξ₁ + Ξ₂) = germCoboundary Ξ₁ + germCoboundary Ξ₂ := by
  ext; simp only [Pi.add_apply, germCoboundary_apply]; abel

/-- Subtraction preservation for `RoughPath.germCoboundary`. -/
theorem germCoboundary_sub (Ξ₁ Ξ₂ : T × T → G) :
    germCoboundary (Ξ₁ - Ξ₂) = germCoboundary Ξ₁ - germCoboundary Ξ₂ := by
  ext; simp only [Pi.sub_apply, germCoboundary_apply]; abel

/-- Negation preservation for `RoughPath.germCoboundary`. -/
theorem germCoboundary_neg (Ξ : T × T → G) : germCoboundary (-Ξ) = -germCoboundary Ξ := by
  ext; simp only [Pi.neg_apply, germCoboundary_apply]; abel

/-- Scalar linearity of `RoughPath.germCoboundary` over any ring acting on $G$. -/
theorem germCoboundary_smul {R : Type*} [Ring R] [Module R G] (c : R) (Ξ : T × T → G) :
    germCoboundary (c • Ξ) = c • germCoboundary Ξ := by
  ext; simp only [Pi.smul_apply, germCoboundary_apply, smul_sub]

/-- The chordal increment $(\delta_1 f)(s, t) = f(t) - f(s)$ of $f : T \to G$. -/
def chordalIncrement (f : T → G) (st : T × T) : G := f st.2 - f st.1

/-- Explicit equational unfolding of `RoughPath.chordalIncrement`. -/
theorem chordalIncrement_def (f : T → G) : chordalIncrement f = fun st ↦ f st.2 - f st.1 := rfl

/-- Pointwise evaluation of `RoughPath.chordalIncrement`. -/
@[simp, grind =] theorem chordalIncrement_apply (f : T → G) (st : T × T) :
    chordalIncrement f st = f st.2 - f st.1 := rfl

/-- Every chordal increment vanishes along the diagonal. -/
@[grind =] theorem chordalIncrement_diag (f : T → G) (t : T) :
    chordalIncrement f (t, t) = 0 := sub_self (f t)

/-- Every chordal increment has vanishing simplex coboundary: $\delta(\delta_1 f) = 0$. -/
@[simp, grind =] theorem germCoboundary_chordalIncrement (f : T → G) :
    germCoboundary (chordalIncrement f) = 0 := by
  ext; simp only [germCoboundary_apply, chordalIncrement_apply, Pi.zero_apply]; abel

/-- Additivity $I(s, t) = I(s, u) + I(u, t)$ across ordered triples $s \le u \le t$ in $S$. -/
def IsOrderedAdditiveOn [Preorder T] (I : T × T → G) (S : Set T) : Prop :=
  ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → I (s, t) = I (s, u) + I (u, t)

/-- Explicit equational unfolding of `RoughPath.IsOrderedAdditiveOn`. -/
theorem isOrderedAdditiveOn_def [Preorder T] (I : T × T → G) (S : Set T) :
    IsOrderedAdditiveOn I S = (∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
      I (s, t) = I (s, u) + I (u, t)) := rfl

/-- Equational characterization of `RoughPath.IsOrderedAdditiveOn`. -/
@[simp, grind =] theorem isOrderedAdditiveOn_iff [Preorder T] {I : T × T → G} {S : Set T} :
    IsOrderedAdditiveOn I S ↔ ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
      I (s, t) = I (s, u) + I (u, t) := Iff.rfl

/-- Characterization of `RoughPath.IsOrderedAdditiveOn` via vanishing of `germCoboundary`. -/
theorem isOrderedAdditiveOn_iff_germCoboundary_eq_zero [Preorder T] {I : T × T → G} {S : Set T} :
    IsOrderedAdditiveOn I S ↔ ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
      germCoboundary I (s, u, t) = 0 := by
  refine ⟨fun hI s u t hs hu ht hsu hut ↦ ?_, fun h0 s u t hs hu ht hsu hut ↦ ?_⟩
  · rw [germCoboundary_apply, hI hs hu ht hsu hut]; abel
  · have h := sub_eq_zero.mp (h0 hs hu ht hsu hut); dsimp only at h; rw [← h]; abel

/-- A map additive on ordered triples in $S$ vanishes along the diagonal of $S$. -/
theorem IsOrderedAdditiveOn.diag_eq_zero [Preorder T] {I : T × T → G} {S : Set T}
    (hI : IsOrderedAdditiveOn I S) {t : T} (ht : t ∈ S) : I (t, t) = 0 :=
  left_eq_add.mp (hI ht ht ht le_rfl le_rfl)

/-- Basepoint subtraction formula $I(s, t) = I(a, t) - I(a, s)$ for $a \le s \le t$ in $S$. -/
theorem IsOrderedAdditiveOn.eq_sub_of_basepoint [Preorder T] {I : T × T → G} {S : Set T}
    (hI : IsOrderedAdditiveOn I S) {a s t : T} (ha : a ∈ S) (hs : s ∈ S) (ht : t ∈ S)
    (has : a ≤ s) (hst : s ≤ t) : I (s, t) = I (a, t) - I (a, s) := by
  rw [hI ha hs ht has hst]; abel

/-- Pointwise difference of two ordered-additive maps on $S$. -/
theorem IsOrderedAdditiveOn.sub [Preorder T] {I₁ I₂ : T × T → G} {S : Set T}
    (h₁ : IsOrderedAdditiveOn I₁ S) (h₂ : IsOrderedAdditiveOn I₂ S) :
    IsOrderedAdditiveOn (I₁ - I₂) S := fun s u t hs hu ht hsu hut ↦ by
  simp only [Pi.sub_apply, h₁ hs hu ht hsu hut, h₂ hs hu ht hsu hut]; abel

/-- Chasles additivity $I(s, t) = I(s, u) + I(u, t)$ across all triples $s, u, t \in S$. -/
def IsChaslesAdditiveOn (I : T × T → G) (S : Set T) : Prop :=
  ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → I (s, t) = I (s, u) + I (u, t)

/-- Explicit equational unfolding of `RoughPath.IsChaslesAdditiveOn`. -/
theorem isChaslesAdditiveOn_def (I : T × T → G) (S : Set T) : IsChaslesAdditiveOn I S =
    (∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → I (s, t) = I (s, u) + I (u, t)) := rfl

/-- Equational characterization of `RoughPath.IsChaslesAdditiveOn`. -/
@[simp, grind =] theorem isChaslesAdditiveOn_iff {I : T × T → G} {S : Set T} :
    IsChaslesAdditiveOn I S ↔
      ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → I (s, t) = I (s, u) + I (u, t) := Iff.rfl

/-- Characterization of `RoughPath.IsChaslesAdditiveOn` via vanishing of `germCoboundary`. -/
theorem isChaslesAdditiveOn_iff_germCoboundary_eq_zero {I : T × T → G} {S : Set T} :
    IsChaslesAdditiveOn I S ↔
      ∀ ⦃s u t : T⦄, s ∈ S → u ∈ S → t ∈ S → germCoboundary I (s, u, t) = 0 := by
  refine ⟨fun hI s u t hs hu ht ↦ ?_, fun h0 s u t hs hu ht ↦ ?_⟩
  · rw [germCoboundary_apply, hI hs hu ht]; abel
  · have h := sub_eq_zero.mp (h0 hs hu ht); dsimp only at h; rw [← h]; abel

/-- A Chasles-additive map on $S$ vanishes along the diagonal of $S$. -/
theorem IsChaslesAdditiveOn.diag_eq_zero {I : T × T → G} {S : Set T}
    (hI : IsChaslesAdditiveOn I S) {t : T} (ht : t ∈ S) : I (t, t) = 0 :=
  left_eq_add.mp (hI ht ht ht)

/-- A Chasles-additive map on $S$ is antisymmetric under swapping endpoints in $S$. -/
theorem IsChaslesAdditiveOn.swap_eq_neg {I : T × T → G} {S : Set T}
    (hI : IsChaslesAdditiveOn I S) {s t : T} (hs : s ∈ S) (ht : t ∈ S) : I (t, s) = -I (s, t) := by
  have h := hI hs ht hs; rw [hI.diag_eq_zero hs] at h; exact eq_neg_of_add_eq_zero_right h.symm

/-- Basepoint subtraction formula $I(s, t) = I(a, t) - I(a, s)$ for a Chasles-additive map. -/
theorem IsChaslesAdditiveOn.eq_sub_of_basepoint {I : T × T → G} {S : Set T}
    (hI : IsChaslesAdditiveOn I S) {a s t : T} (ha : a ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    I (s, t) = I (a, t) - I (a, s) := by rw [hI ha hs ht]; abel

/-- Every chordal increment $\delta_1 f$ is Chasles-additive on any subset $S \subseteq T$. -/
theorem isChaslesAdditiveOn_chordalIncrement (f : T → G) (S : Set T) :
    IsChaslesAdditiveOn (chordalIncrement f) S := fun _ _ _ _ _ _ ↦ by
  simp only [chordalIncrement_apply]; abel

/-- Every Chasles-additive map on a preordered domain is additive on ordered triples. -/
theorem IsChaslesAdditiveOn.isOrderedAdditiveOn [Preorder T] {I : T × T → G} {S : Set T}
    (hI : IsChaslesAdditiveOn I S) : IsOrderedAdditiveOn I S := fun _ _ _ hs hu ht _ _ ↦ hI hs hu ht

/-- Every chordal increment $\delta_1 f$ on a preordered domain is additive on ordered triples. -/
theorem isOrderedAdditiveOn_chordalIncrement [Preorder T] (f : T → G) (S : Set T) :
    IsOrderedAdditiveOn (chordalIncrement f) S :=
  (isChaslesAdditiveOn_chordalIncrement f S).isOrderedAdditiveOn

/-- On a linearly ordered domain, Chasles additivity on $S$ is equivalent to ordered additivity on
$S$ together with antisymmetry $I(t, s) = -I(s, t)$ on $S$. -/
theorem isChaslesAdditiveOn_iff_isOrderedAdditiveOn_and_swap [LinearOrder T]
    {I : T × T → G} {S : Set T} : IsChaslesAdditiveOn I S ↔
      IsOrderedAdditiveOn I S ∧ ∀ s ∈ S, ∀ t ∈ S, I (t, s) = -I (s, t) := by
  refine ⟨fun hI ↦ ⟨hI.isOrderedAdditiveOn, fun s hs t ht ↦ hI.swap_eq_neg hs ht⟩,
    fun ⟨hord, hswap⟩ s u t hs hu ht ↦ ?_⟩
  rcases le_total s u with hsu | hus <;> rcases le_total u t with hut | htu
  · exact hord hs hu ht hsu hut
  · rcases le_total s t with hst | hts <;> [rw [hswap t ht u hu, hord hs ht hu hst htu];
      rw [hswap t ht s hs, hswap t ht u hu, hord ht hs hu hts hsu]] <;> abel
  · rcases le_total s t with hst | hts <;> [rw [hswap u hu s hs, hord hu hs ht hus hst];
      rw [hswap t ht s hs, hswap u hu s hs, hord hu ht hs hut hts]] <;> abel
  · rw [hswap t ht s hs, hswap u hu s hs, hswap t ht u hu, hord ht hu hs htu hus]; abel
end CoboundaryAndAdditivity

section PartitionAndDyadicSums
section PartitionMonoid
variable {T G : Type*} [AddCommMonoid G]
/-- The partition germ sum $\mathcal{S}(\Xi, \pi) = \sum_{i=0}^{m-1} \Xi(\pi_i, \pi_{i+1})$. -/
def partitionGermSum {m : ℕ} (Ξ : T × T → G) (π : Fin (m + 1) → T) : G :=
  ∑ i : Fin m, Ξ (π i.castSucc, π i.succ)

/-- Explicit equational unfolding of `RoughPath.partitionGermSum`. -/
theorem partitionGermSum_def {m : ℕ} (Ξ : T × T → G) (π : Fin (m + 1) → T) :
    partitionGermSum Ξ π = ∑ i : Fin m, Ξ (π i.castSucc, π i.succ) := rfl

/-- The partition germ sum over a single-node (`m = 0`) partition vanishes. -/
@[simp, grind =] theorem partitionGermSum_zero (Ξ : T × T → G) (π : Fin 1 → T) :
    partitionGermSum Ξ π = 0 := by simp [partitionGermSum]

/-- The partition germ sum over a two-node (`m = 1`) partition evaluates to `Ξ (π 0, π 1)`. -/
@[simp, grind =] theorem partitionGermSum_one (Ξ : T × T → G) (π : Fin 2 → T) :
    partitionGermSum Ξ π = Ξ (π 0, π 1) := by simp [partitionGermSum]

/-- Explicit two-step formula for `RoughPath.partitionGermSum`. -/
theorem partitionGermSum_two (Ξ : T × T → G) (π : Fin 3 → T) :
    partitionGermSum Ξ π = Ξ (π 0, π 1) + Ξ (π 1, π 2) := by
  simp [partitionGermSum, Fin.sum_univ_two]

/-- Splitting `RoughPath.partitionGermSum` along $\mathrm{Fin}(m_1 + m_2 + 1)$. -/
theorem partitionGermSum_split {m₁ m₂ : ℕ} (Ξ : T × T → G) (π : Fin (m₁ + m₂ + 1) → T) :
    partitionGermSum Ξ π =
      partitionGermSum Ξ (fun i : Fin (m₁ + 1) ↦ π (Fin.castLE (by omega) i)) +
      partitionGermSum Ξ (fun j : Fin (m₂ + 1) ↦ π ⟨m₁ + j, by omega⟩) := by
  simp only [partitionGermSum]; rw [Fin.sum_univ_add]; rfl
end PartitionMonoid
/-- The partition germ sum of a chordal increment telescopes to $f(\pi_m) - f(\pi_0)$. -/
@[simp, grind =] theorem partitionGermSum_chordalIncrement {T G : Type*} [AddCommGroup G] {m : ℕ}
    (f : T → G) (π : Fin (m + 1) → T) :
    partitionGermSum (chordalIncrement f) π = f (π (Fin.last m)) - f (π 0) := by
  induction m with
  | zero => simp [partitionGermSum]
  | succ m ih =>
    simp only [partitionGermSum, Fin.sum_univ_castSucc]
    rw [show ∑ i : Fin m, chordalIncrement f (π i.castSucc.castSucc, π i.castSucc.succ) =
        partitionGermSum (chordalIncrement f) (fun i : Fin (m + 1) ↦ π i.castSucc) from rfl,
      ih (fun i : Fin (m + 1) ↦ π i.castSucc)]
    simp only [chordalIncrement_apply, Fin.castSucc_zero, Fin.succ_last]; abel

/-- The $k$-th node $t^{(n)}_k(s, t) = s + k \cdot 2^{-n}(t - s)$ of the level-$n$ dyadic grid. -/
noncomputable def dyadicInterpNode (n : ℕ) (s t : ℝ) (k : Fin (2 ^ n + 1)) : ℝ :=
  s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ n)

/-- Explicit equational unfolding of `RoughPath.dyadicInterpNode`. -/
theorem dyadicInterpNode_def (n : ℕ) (s t : ℝ) :
    dyadicInterpNode n s t = fun k : Fin (2 ^ n + 1) ↦ s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ n) := rfl

/-- Pointwise evaluation of `RoughPath.dyadicInterpNode`. -/
@[grind =] theorem dyadicInterpNode_apply (n : ℕ) (s t : ℝ) (k : Fin (2 ^ n + 1)) :
    dyadicInterpNode n s t k = s + (k : ℝ) * ((t - s) / (2 : ℝ) ^ n) := rfl

/-- The initial level-$n$ dyadic node $t^{(n)}_0(s, t)$ equals $s$. -/
@[simp, grind =] theorem dyadicInterpNode_zero (n : ℕ) (s t : ℝ) :
    dyadicInterpNode n s t 0 = s := by simp [dyadicInterpNode]

/-- The terminal level-$n$ dyadic node $t^{(n)}_{2^n}(s, t)$ equals $t$. -/
@[simp, grind =] theorem dyadicInterpNode_last (n : ℕ) (s t : ℝ) :
    dyadicInterpNode n s t (Fin.last (2 ^ n)) = t := by
  simp only [dyadicInterpNode, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2]; ring

/-- Consecutive dyadic step increment $t^{(n)}_{k+1}(s, t) - t^{(n)}_k(s, t) = 2^{-n}(t - s)$. -/
theorem dyadicInterpNode_succ_sub_castSucc (n : ℕ) (s t : ℝ) (k : Fin (2 ^ n)) :
    dyadicInterpNode n s t k.succ - dyadicInterpNode n s t k.castSucc = (t - s) / (2 : ℝ) ^ n := by
  simp only [dyadicInterpNode, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- When $s \le t$, `RoughPath.dyadicInterpNode n s t` is monotone in the node index. -/
theorem monotone_dyadicInterpNode (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    Monotone (dyadicInterpNode n s t) := fun i j hij ↦ by
  simp only [dyadicInterpNode]
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i : ℝ) ≤ j)
    (div_nonneg (sub_nonneg.mpr hst) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))]

/-- When $s \le t$, every dyadic node $t^{(n)}_k(s, t)$ lies in $[s, t]$. -/
theorem dyadicInterpNode_mem_Icc (n : ℕ) {s t : ℝ} (hst : s ≤ t) (k : Fin (2 ^ n + 1)) :
    dyadicInterpNode n s t k ∈ Set.Icc s t :=
  ⟨by simpa using monotone_dyadicInterpNode n hst (Fin.zero_le k),
   by have h := monotone_dyadicInterpNode n hst (Fin.le_last k); rwa [dyadicInterpNode_last] at h⟩
section DyadicMonoid
variable {E : Type*} [AddCommMonoid E]
/-- The level-$n$ dyadic refinement sum $\mathcal{D}_n \Xi(s, t)$. -/
noncomputable def dyadicGermSum (n : ℕ) (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) : E :=
  partitionGermSum Ξ (dyadicInterpNode n st.1 st.2)

/-- Explicit equational unfolding of `RoughPath.dyadicGermSum`. -/
theorem dyadicGermSum_def (n : ℕ) (Ξ : ℝ × ℝ → E) :
    dyadicGermSum n Ξ = fun st : ℝ × ℝ ↦ partitionGermSum Ξ (dyadicInterpNode n st.1 st.2) := rfl

/-- Pointwise evaluation of `RoughPath.dyadicGermSum` in terms of `partitionGermSum`. -/
@[grind =] theorem dyadicGermSum_apply (n : ℕ) (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) :
    dyadicGermSum n Ξ st = partitionGermSum Ξ (dyadicInterpNode n st.1 st.2) := rfl

/-- At level $n = 0$, $\mathcal{D}_0 \Xi(s, t) = \Xi(s, t)$. -/
@[simp, grind =] theorem dyadicGermSum_zero (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) :
    dyadicGermSum 0 Ξ st = Ξ st := by
  rcases st with ⟨s, t⟩; rw [dyadicGermSum_apply, partitionGermSum_one, dyadicInterpNode_zero]
  exact congrArg (fun x ↦ Ξ (s, x)) (dyadicInterpNode_last 0 s t)

/-- Additivity of `RoughPath.dyadicGermSum` in the germ. -/
theorem dyadicGermSum_add (n : ℕ) (Ξ₁ Ξ₂ : ℝ × ℝ → E) (st : ℝ × ℝ) :
    dyadicGermSum n (Ξ₁ + Ξ₂) st = dyadicGermSum n Ξ₁ st + dyadicGermSum n Ξ₂ st := by
  simp only [dyadicGermSum, partitionGermSum, Pi.add_apply, Finset.sum_add_distrib]

/-- Scalar linearity of `RoughPath.dyadicGermSum` in the germ. -/
theorem dyadicGermSum_smul {R : Type*} [Semiring R] [Module R E] (n : ℕ) (c : R)
    (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) : dyadicGermSum n (c • Ξ) st = c • dyadicGermSum n Ξ st := by
  simp only [dyadicGermSum, partitionGermSum, Pi.smul_apply, Finset.smul_sum]

/-- Midpoint decomposition of `RoughPath.dyadicGermSum` at level $n + 1$. -/
theorem dyadicGermSum_succ_eq_add_midpoint (n : ℕ) (Ξ : ℝ × ℝ → E) (s t : ℝ) :
    dyadicGermSum (n + 1) Ξ (s, t) =
      dyadicGermSum n Ξ (s, (s + t) / 2) + dyadicGermSum n Ξ ((s + t) / 2, t) := by
  have heq : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  let π' : Fin (2 ^ n + 2 ^ n + 1) → ℝ :=
    fun k ↦ dyadicInterpNode (n + 1) s t (Fin.cast (congrArg (· + 1) heq.symm) k)
  rw [show dyadicGermSum (n + 1) Ξ (s, t) = partitionGermSum Ξ π' from
    (Fin.sum_congr' _ heq.symm).symm, partitionGermSum_split]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext <;>
      simp only [π', dyadicInterpNode, Fin.val_cast, Fin.val_castLE, Fin.val_castSucc,
        Fin.val_succ, pow_succ] <;> ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    congr 1; ext <;> simp only [π', dyadicInterpNode, Fin.val_cast, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ] <;> field_simp [h2] <;> ring
end DyadicMonoid
/-- Subtraction linearity of `RoughPath.dyadicGermSum` in the germ. -/
theorem dyadicGermSum_sub {E : Type*} [AddCommGroup E] (n : ℕ) (Ξ₁ Ξ₂ : ℝ × ℝ → E) (st : ℝ × ℝ) :
    dyadicGermSum n (Ξ₁ - Ξ₂) st = dyadicGermSum n Ξ₁ st - dyadicGermSum n Ξ₂ st := by
  simp only [dyadicGermSum, partitionGermSum, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Every level-$n$ dyadic refinement sum of a chordal increment telescopes to $f(t) - f(s)$. -/
@[simp, grind =] theorem dyadicGermSum_chordalIncrement {E : Type*} [AddCommGroup E] (n : ℕ)
    (f : ℝ → E) (st : ℝ × ℝ) : dyadicGermSum n (chordalIncrement f) st = f st.2 - f st.1 := by
  rw [dyadicGermSum_apply, partitionGermSum_chordalIncrement, dyadicInterpNode_last,
    dyadicInterpNode_zero]

/-- Exact coboundary telescoping identity between consecutive dyadic levels. -/
theorem dyadicGermSum_sub_succ_eq_sum_germCoboundary {E : Type*} [AddCommGroup E] (n : ℕ)
    (Ξ : ℝ × ℝ → E) (s t : ℝ) : dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + 1) Ξ (s, t) =
      ∑ k : Fin (2 ^ n), germCoboundary Ξ (dyadicInterpNode n s t k.castSucc,
        (dyadicInterpNode n s t k.castSucc + dyadicInterpNode n s t k.succ) / 2,
        dyadicInterpNode n s t k.succ) := by
  induction n generalizing s t with
  | zero =>
    rw [dyadicGermSum_succ_eq_add_midpoint, dyadicGermSum_zero, dyadicGermSum_zero,
      dyadicGermSum_zero]
    simp only [Nat.pow_zero, Fin.sum_univ_one]
    rw [show (0 : Fin 1).castSucc = (0 : Fin (2 ^ 0 + 1)) from rfl,
      show (0 : Fin 1).succ = Fin.last (2 ^ 0) from rfl, dyadicInterpNode_zero,
      dyadicInterpNode_last, germCoboundary_apply]
    abel
  | succ n ih =>
    have hsplit : ∑ k : Fin (2 ^ (n + 1)),
        germCoboundary Ξ (dyadicInterpNode (n + 1) s t k.castSucc,
        (dyadicInterpNode (n + 1) s t k.castSucc + dyadicInterpNode (n + 1) s t k.succ) / 2,
        dyadicInterpNode (n + 1) s t k.succ) =
      (∑ i : Fin (2 ^ n), germCoboundary Ξ (dyadicInterpNode n s ((s + t) / 2) i.castSucc,
          (dyadicInterpNode n s ((s + t) / 2) i.castSucc +
            dyadicInterpNode n s ((s + t) / 2) i.succ) / 2,
          dyadicInterpNode n s ((s + t) / 2) i.succ)) +
      (∑ j : Fin (2 ^ n), germCoboundary Ξ (dyadicInterpNode n ((s + t) / 2) t j.castSucc,
          (dyadicInterpNode n ((s + t) / 2) t j.castSucc +
            dyadicInterpNode n ((s + t) / 2) t j.succ) / 2,
          dyadicInterpNode n ((s + t) / 2) t j.succ)) := by
      have heq : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [← Fin.sum_congr' _ heq.symm, Fin.sum_univ_add]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext <;>
          simp only [dyadicInterpNode, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc,
            Fin.val_succ, pow_succ] <;> ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        congr 1; ext <;> simp only [dyadicInterpNode, Fin.val_cast, Fin.val_natAdd,
          Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ] <;>
          field_simp [h2] <;> ring
    rw [dyadicGermSum_succ_eq_add_midpoint n, dyadicGermSum_succ_eq_add_midpoint (n + 1),
      show ∀ a b c d : E, (a + b) - (c + d) = (a - c) + (b - d) by intros; abel,
      ih s ((s + t) / 2), ih ((s + t) / 2) t, hsplit]
end PartitionAndDyadicSums

section SewingConstAndHelpers
/-- The Young–Lê sewing constant $C_{\mathrm{sew}}(\theta) = 1 + 2 / (1 - 2^{1 - \theta})$. -/
noncomputable def sewingConst (θ : ℝ) : ℝ := 1 + 2 / (1 - (2 : ℝ) ^ (1 - θ))

/-- Explicit equational unfolding of `RoughPath.sewingConst`. -/
theorem sewingConst_def (θ : ℝ) : sewingConst θ = 1 + 2 / (1 - (2 : ℝ) ^ (1 - θ)) := rfl

/-- For $\theta > 1$, the sewing constant $C_{\mathrm{sew}}(\theta)$ is strictly positive. -/
theorem sewingConst_pos {θ : ℝ} (hθ : 1 < θ) : 0 < sewingConst θ := by
  have hr : (2 : ℝ) ^ (1 - θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [sewingConst_def]; linarith [div_pos zero_lt_two (sub_pos.mpr hr)]

private noncomputable def coarseningConst : ℕ → ℝ → ℝ
  | 0, _ | 1, _ => 0
  | 2, _ => 1
  | m + 3, θ => coarseningConst (m + 2) θ + (2 / ((m : ℝ) + 2)) ^ θ

private lemma coarseningConst_le_sewingConst {θ : ℝ} (hθ : 1 < θ) (m : ℕ) :
    coarseningConst m θ ≤ sewingConst θ := by
  have hr_pos : 0 < (2 : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos zero_lt_two _
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - θ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  rcases m with _ | _ | m'
  · simp only [coarseningConst, sewingConst]; linarith [div_nonneg zero_le_two h1mr.le]
  · simp only [coarseningConst, sewingConst]; linarith [div_nonneg zero_le_two h1mr.le]
  · have hsum_eq : ∀ k : ℕ, coarseningConst (k + 2) θ =
        1 + ∑ n ∈ Finset.Ico (2 : ℕ) (k + 2), (2 / (n : ℝ)) ^ θ := fun k ↦ by
      induction k with
      | zero => simp [coarseningConst]
      | succ k ih =>
        rw [show k + 1 + 2 = k + 3 by omega, coarseningConst, ih, show k + 1 + 2 = (k + 2) + 1 by
          omega, Finset.sum_Ico_succ_top (by omega : (2 : ℕ) ≤ k + 2)]; push_cast; ring
    have hdyadic : ∀ K : ℕ, ∑ n ∈ Finset.Ico (2 : ℕ) (2 ^ (K + 1)), (2 / (n : ℝ)) ^ θ ≤
        ∑ k ∈ Finset.range K, 2 * ((2 : ℝ) ^ (1 - θ)) ^ k := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        let A : ℕ := 2 ^ (K + 1); let B : ℕ := 2 ^ (K + 1 + 1)
        have h2le : (2 : ℕ) ≤ A :=
          (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos K)
        change ∑ n ∈ Finset.Ico (2 : ℕ) B, (2 / (n : ℝ)) ^ θ ≤ _
        rw [← Finset.sum_Ico_consecutive _ h2le
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)),
          Finset.sum_range_succ]
        refine add_le_add ih ((Finset.sum_le_card_nsmul _ _ ((2 / (2 : ℝ) ^ (K + 1)) ^ θ)
          fun n hn ↦ ?_).trans ?_)
        · have hpos : 0 < ((2 : ℝ) ^ (K + 1)) := by positivity
          have hge : ((2 : ℝ) ^ (K + 1)) ≤ n := by
            simpa [A] using (by exact_mod_cast (Finset.mem_Ico.mp hn).1 : (A : ℝ) ≤ n)
          exact Real.rpow_le_rpow (div_nonneg zero_le_two (hpos.trans_le hge).le)
            (div_le_div_of_nonneg_left zero_le_two hpos hge) (by linarith)
        · rw [show (Finset.Ico A B).card = A by
              rw [Nat.card_Ico]; have : B = A + A := by dsimp [A, B]; ring
              omega, nsmul_eq_mul]; simp only [A, Nat.cast_pow, Nat.cast_ofNat]
          rw [show 2 / (2 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (-(K : ℝ)) by
              rw [pow_succ', div_mul_eq_div_div, div_self two_ne_zero, one_div,
                ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two],
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 (K + 1), ← Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) K, ← Real.rpow_mul zero_le_two]
          nth_rw 2 [← Real.rpow_one 2]; rw [← Real.rpow_add zero_lt_two]
          exact le_of_eq (by congr 1; push_cast; ring)
    have hsub : Finset.Ico (2 : ℕ) (m' + 2) ⊆ Finset.Ico (2 : ℕ) (2 ^ (m' + 1)) := by
      refine Finset.Ico_subset_Ico_right ?_; have := Nat.lt_two_pow_self (n := m' + 1); omega
    have hsum_le : ∑ n ∈ Finset.Ico (2 : ℕ) (m' + 2), (2 / (n : ℝ)) ^ θ ≤
        ∑ n ∈ Finset.Ico (2 : ℕ) (2 ^ (m' + 1)), (2 / (n : ℝ)) ^ θ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hs : ∑ k ∈ Finset.range m', ((2 : ℝ) ^ (1 - θ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (1 - θ)) :=
      (le_div_iff₀ h1mr).mpr
        (by linarith [geom_sum_mul_neg ((2 : ℝ) ^ (1 - θ)) m', pow_nonneg hr_pos.le m'])
    have hmul : ∑ k ∈ Finset.range m', 2 * ((2 : ℝ) ^ (1 - θ)) ^ k ≤
        2 / (1 - (2 : ℝ) ^ (1 - θ)) := by
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq (by ring)
    rw [hsum_eq m', sewingConst]; linarith [hsum_le.trans ((hdyadic m').trans hmul)]

private lemma partitionGermSum_removeInterior {T G : Type*} [AddCommGroup G] {m : ℕ}
    (Ξ : T × T → G) (π : Fin (m + 3) → T) (j : Fin (m + 1)) : partitionGermSum Ξ π -
        partitionGermSum Ξ (fun i : Fin (m + 2) ↦ π (j.succ.castSucc.succAbove i)) =
      -germCoboundary Ξ (π j.castSucc.castSucc, π j.succ.castSucc, π j.succ.succ) := by
  simp only [partitionGermSum, germCoboundary]
  rw [Fin.sum_univ_succAbove _ j.castSucc, Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove _ j]
  have h12 : ∀ i : Fin m, (j.castSucc.succAbove (j.succAbove i)).castSucc =
        j.succ.castSucc.succAbove (j.succAbove i).castSucc ∧
      (j.castSucc.succAbove (j.succAbove i)).succ =
        j.succ.castSucc.succAbove (j.succAbove i).succ := fun i ↦ by
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.succAbove] <;> split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [(h12 i).1, (h12 i).2]]
  have hj : (j.castSucc.succAbove j).castSucc = j.succ.castSucc ∧
      (j.castSucc.succAbove j).succ = j.succ.succ ∧
      j.succ.castSucc.succAbove j.castSucc = j.castSucc.castSucc ∧
      j.succ.castSucc.succAbove j.succ = j.succ.succ := by
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.succAbove] <;>
      split_ifs with h <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, show j.castSucc.succ = j.succ.castSucc from rfl]; abel

private lemma sum_fin_control_le {α : Type*} [Preorder α] {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {m : ℕ} {π : Fin (m + 1) → α} (hmono : Monotone π) (hS : ∀ i, π i ∈ S) :
    ∑ i : Fin m, ω (π i.castSucc, π i.succ) ≤ ω (π 0, π (Fin.last m)) := by
  let u : ℕ → α := fun k ↦ π ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩
  convert hω.sum_range_le (u := u) (n := m) (fun _ _ ↦ hS _)
    (fun k _ ↦ hmono (Fin.mk_le_mk.mpr (min_le_min_right m (Nat.le_succ k)))) using 1
  · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [u, Nat.min_eq_left (Nat.le_of_lt i.isLt), Nat.min_eq_left i.isLt]; rfl
  · simp [u, Fin.last]

private lemma sum_two_step_control_le {α : Type*} [Preorder α] {ω : α × α → ℝ≥0} {S : Set α}
    (hω : IsControlOn ω S) {m : ℕ} {π : Fin (m + 3) → α} (hmono : Monotone π) (hS : ∀ i, π i ∈ S) :
    ∑ j : Fin (m + 1), ω (π j.castSucc.castSucc, π j.succ.succ) ≤
      2 * ω (π 0, π (Fin.last (m + 2))) := by
  let u : ℕ → α := fun i ↦ π ⟨min i (m + 2), Nat.lt_succ_of_le (Nat.min_le_right i _)⟩
  have hum : Monotone u := fun _ _ hij ↦ hmono (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
  have hsplit : ∀ r : ℕ, ∑ j ∈ Finset.range (2 * r), ω (u j, u (j + 2)) =
      (∑ k ∈ Finset.range r, ω (u (2 * k), u (2 * (k + 1)))) +
      (∑ k ∈ Finset.range r, ω (u (2 * k + 1), u (2 * (k + 1) + 1))) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show 2 * r + 2 = 2 * (r + 1) by omega,
        show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega]; abel
  have heven := hω.sum_range_le (u := fun k ↦ u (2 * k)) (n := m + 1)
    (fun _ _ ↦ hS _) (fun _ _ ↦ hum (by omega))
  have hodd := (hω.sum_range_le (u := fun k ↦ u (2 * k + 1)) (n := m + 1)
    (fun _ _ ↦ hS _) (fun _ _ ↦ hum (by omega))).trans
    (hω.mono_endpoints (s := u 0) (t := u (2 * (m + 1) + 1)) (hS _) (hS _) (hS _) (hS _)
      (hum (by omega)) (hum (by omega)) le_rfl)
  have heq : ∑ j : Fin (m + 1), ω (π j.castSucc.castSucc, π j.succ.succ) =
      ∑ j ∈ Finset.range (m + 1), ω (u j, u (j + 2)) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [u, Nat.min_eq_left (by omega : (j : ℕ) ≤ m + 2),
        Nat.min_eq_left (by omega : (j : ℕ) + 2 ≤ m + 2)]; rfl
  simp only [u, mul_zero, zero_min, Nat.min_eq_right (by omega : m + 2 ≤ 2 * (m + 1)),
    Nat.min_eq_right (by omega : m + 2 ≤ 2 * (m + 1) + 1)] at heven hodd
  rw [heq]; exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans
    ((hsplit (m + 1)).le.trans ((add_le_add heven hodd).trans (two_mul _).symm.le))

/-- A germ whose simplex coboundary is bounded by $K \omega(u, w)^\theta$ ($\theta > 1$) for a
superadditive control $\omega$ on $S$ vanishes along the diagonal of $S$. -/
theorem germ_diag_eq_zero_of_coboundary_control {E : Type*} [NormedAddCommGroup E]
    {S : Set ℝ} {ω : ℝ × ℝ → ℝ≥0} {Ξ : ℝ × ℝ → E} {K θ : ℝ} (hω : IsControlOn ω S) (hθ : 1 < θ)
    (hcob : ∀ ⦃u v w : ℝ⦄, u ∈ S → v ∈ S → w ∈ S → u ≤ v → v ≤ w →
      ‖germCoboundary Ξ (u, v, w)‖ ≤ K * (ω (u, w) : ℝ) ^ θ) {t : ℝ} (ht : t ∈ S) :
    Ξ (t, t) = 0 := by
  have hbound := hcob ht ht ht le_rfl le_rfl
  rw [hω.diag_eq_zero ht, NNReal.coe_zero, Real.zero_rpow (by linarith), mul_zero,
    show germCoboundary Ξ (t, t, t) = -Ξ (t, t) by rw [germCoboundary_apply]; abel,
    norm_neg] at hbound; exact norm_le_zero_iff.mp hbound

/-- Identity relating $((2 : \mathbb{R})^{1 - \theta})^n$ and $2^{-n(\theta - 1)}$. -/
theorem rpow_one_sub_pow_eq_rpow_neg_mul (θ : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ (1 - θ)) ^ n = (2 : ℝ) ^ (-(n : ℝ) * (θ - 1)) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n, ← Real.rpow_mul zero_le_two]; congr 1; ring
end SewingConstAndHelpers

section GreedyControl
variable {E : Type*} [NormedAddCommGroup E] {S : Set ℝ} {ω : ℝ × ℝ → ℝ≥0} {Ξ : ℝ × ℝ → E}
  {K θ : ℝ} (hω : IsControlOn ω S) (hθ : 1 < θ) (hK : 0 ≤ K)
  (hcob : ∀ ⦃u v w : ℝ⦄, u ∈ S → v ∈ S → w ∈ S → u ≤ v → v ≤ w →
    ‖germCoboundary Ξ (u, v, w)‖ ≤ K * (ω (u, w) : ℝ) ^ θ)
include hω hθ hK hcob in
/-- Young–Lê greedy partition coarsening bound under a superadditive control $\omega$ on $S$. -/
theorem norm_partitionGermSum_sub_le_of_control {m : ℕ} {π : Fin (m + 1) → ℝ}
    (hmono : Monotone π) (hS : ∀ i, π i ∈ S) :
    ‖partitionGermSum Ξ π - Ξ (π 0, π (Fin.last m))‖ ≤
      K * sewingConst θ * (ω (π 0, π (Fin.last m)) : ℝ) ^ θ := by
  have hfin : ∀ (k : ℕ) (p : Fin (k + 1) → ℝ), Monotone p → (∀ i, p i ∈ S) →
      ‖partitionGermSum Ξ p - Ξ (p 0, p (Fin.last k))‖ ≤
        K * coarseningConst k θ * (ω (p 0, p (Fin.last k)) : ℝ) ^ θ := by
    intro k; induction k with
    | zero => intro p _ hpS; simp [coarseningConst,
        germ_diag_eq_zero_of_coboundary_control hω hθ hcob (hpS 0)]
    | succ k ih =>
      rcases k with _ | _ | m'
      · intro p _ _; simp [coarseningConst, partitionGermSum_one]
      · intro p hpm hpS; change ‖partitionGermSum Ξ p - Ξ (p 0, p 2)‖ ≤ _
        rw [show partitionGermSum Ξ p - Ξ (p 0, p 2) = -germCoboundary Ξ (p 0, p 1, p 2) by
          rw [partitionGermSum_two, germCoboundary_apply]; abel, norm_neg, coarseningConst, mul_one]
        exact hcob (hpS 0) (hpS 1) (hpS 2) (hpm (by decide)) (hpm (by decide))
      · intro p hpm hpS
        have hsum_le : ∑ j : Fin (m' + 2), (ω (p j.castSucc.castSucc, p j.succ.succ) : ℝ) ≤
            ∑ _ : Fin (m' + 2), (2 / ((m' : ℝ) + 2)) * (ω (p 0, p (Fin.last (m' + 3))) : ℝ) := by
          have hreal : ∑ j : Fin (m' + 2), (ω (p j.castSucc.castSucc, p j.succ.succ) : ℝ) ≤
              2 * (ω (p 0, p (Fin.last (m' + 3))) : ℝ) :=
            by exact_mod_cast sum_two_step_control_le hω hpm hpS
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm_ne : ((m' : ℝ) + 2) ≠ 0 := by positivity
          have hrhs : ((m' + 2 : ℕ) : ℝ) * (2 / ((m' : ℝ) + 2) *
              (ω (p 0, p (Fin.last (m' + 3))) : ℝ)) =
              2 * (ω (p 0, p (Fin.last (m' + 3))) : ℝ) := by push_cast; field_simp [hm_ne]
          linarith
        obtain ⟨j, _, hj_le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_le
        let p_rem : Fin (m' + 3) → ℝ := fun i ↦ p (j.succ.castSucc.succAbove i)
        have hrem : p_rem 0 = p 0 ∧ p_rem (Fin.last (m' + 2)) = p (Fin.last (m' + 3)) := by
          refine ⟨congrArg p (Fin.ext ?_), congrArg p (Fin.ext ?_)⟩ <;>
            simp only [Fin.succAbove] <;> split_ifs with hlt <;>
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
              at * <;> omega
        have hih := ih p_rem (hpm.comp (Fin.strictMono_succAbove _).monotone) (fun _ ↦ hpS _)
        rw [hrem.1, hrem.2] at hih
        have hcob_j : ‖germCoboundary Ξ (p j.castSucc.castSucc, p j.succ.castSucc, p j.succ.succ)‖ ≤
            K * ((2 / ((m' : ℝ) + 2)) ^ θ * (ω (p 0, p (Fin.last (m' + 3))) : ℝ) ^ θ) :=
          (hcob (hpS _) (hpS _) (hpS _) (hpm (Nat.le_succ _)) (hpm (Nat.le_succ _))).trans
            ((by gcongr : _ ≤ K * ((2 / ((m' : ℝ) + 2) *
              (ω (p 0, p (Fin.last (m' + 3))) : ℝ)) ^ θ)).trans_eq
              (by rw [Real.mul_rpow (by positivity) (NNReal.coe_nonneg _)]))
        have hstep := partitionGermSum_removeInterior Ξ p j
        calc ‖partitionGermSum Ξ p - Ξ (p 0, p (Fin.last (m' + 3)))‖
            = ‖(partitionGermSum Ξ p_rem - Ξ (p 0, p (Fin.last (m' + 3)))) +
                (partitionGermSum Ξ p - partitionGermSum Ξ p_rem)‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans ((by rw [hstep, norm_neg] : _ ≤ _).trans
              (add_le_add hih hcob_j))
          _ = K * coarseningConst (m' + 1 + 1 + 1) θ *
                (ω (p 0, p (Fin.last (m' + 3))) : ℝ) ^ θ := by dsimp [coarseningConst]; ring
  refine (hfin m π hmono hS).trans ?_; have hc := coarseningConst_le_sewingConst hθ m; gcongr

include hω hθ hK hcob in
/-- Block-wise partition refinement bound comparing $\sum_i \mathcal{S}(\Xi, \pi'\!_i)$ and
$\mathcal{S}(\Xi, \pi)$ for ordered subpartitions $\pi'\!_i$ of $[\pi_i, \pi_{i+1}]$ in $S$. -/
theorem norm_partitionGermSum_refinement_sub_le {m : ℕ} (hm : 1 ≤ m) {π : Fin (m + 1) → ℝ}
    (hmono : Monotone π) (hS : ∀ i, π i ∈ S) {r : Fin m → ℕ} (π' : ∀ i : Fin m, Fin (r i + 1) → ℝ)
    (hmono' : ∀ i, Monotone (π' i)) (hS' : ∀ i k, π' i k ∈ S) (hend0 : ∀ i, π' i 0 = π i.castSucc)
    (hend_last : ∀ i, π' i (Fin.last (r i)) = π i.succ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    ‖(∑ i : Fin m, partitionGermSum Ξ (π' i)) - partitionGermSum Ξ π‖ ≤
        K * sewingConst θ * ∑ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ^ θ ∧
      K * sewingConst θ * ∑ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ^ θ ≤
        K * sewingConst θ *
          (Finset.univ.sup' hne (fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ))) ^ (θ - 1) *
          (ω (π 0, π (Fin.last m)) : ℝ) := by
  let i0 : Fin m := ⟨0, hm⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i0⟩
  refine ⟨?_, ?_⟩
  · rw [partitionGermSum_def, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (by rw [← Finset.mul_sum]))
    simpa only [hend0 i, hend_last i] using
      norm_partitionGermSum_sub_le_of_control hω hθ hK hcob (hmono' i) (hS' i)
  · set M : ℝ := Finset.univ.sup' hne fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ)
    have hM0 : 0 ≤ M := (NNReal.coe_nonneg (ω (π i0.castSucc, π i0.succ))).trans
      (Finset.le_sup' (fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ)) (Finset.mem_univ i0))
    have hterm : ∀ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ^ θ ≤
        M ^ (θ - 1) * (ω (π i.castSucc, π i.succ) : ℝ) := fun i ↦ by
      have hleM : (ω (π i.castSucc, π i.succ) : ℝ) ≤ M :=
        Finset.le_sup' (fun j : Fin m ↦ (ω (π j.castSucc, π j.succ) : ℝ)) (Finset.mem_univ i)
      conv_lhs => rw [show θ = (θ - 1) + 1 by ring]
      rw [Real.rpow_add_one' (NNReal.coe_nonneg _) (by linarith)]; gcongr
    have hsum_ω : ∑ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ≤ (ω (π 0, π (Fin.last m)) : ℝ) :=
      by exact_mod_cast sum_fin_control_le hω hmono hS
    have hsew0 : 0 ≤ K * sewingConst θ := mul_nonneg hK (sewingConst_pos hθ).le
    calc K * sewingConst θ * ∑ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ^ θ
        ≤ K * sewingConst θ * ∑ i : Fin m, M ^ (θ - 1) * (ω (π i.castSucc, π i.succ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hsew0
      _ = K * sewingConst θ * M ^ (θ - 1) * ∑ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ K * sewingConst θ * M ^ (θ - 1) * (ω (π 0, π (Fin.last m)) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ω (mul_nonneg hsew0 (Real.rpow_nonneg hM0 _))

include hω hθ hK hcob in
/-- Uniform-mesh specialization of `RoughPath.norm_partitionGermSum_refinement_sub_le` for all
$m \ge 0$ when $\omega(\pi_i, \pi_{i+1}) \le \varepsilon$ ($0 \le \varepsilon$). -/
theorem norm_partitionGermSum_refinement_sub_le_of_mesh {ε : ℝ} (hε : 0 ≤ ε)
    {m : ℕ} {π : Fin (m + 1) → ℝ} (hmono : Monotone π) (hS : ∀ i, π i ∈ S)
    (hmesh : ∀ i : Fin m, (ω (π i.castSucc, π i.succ) : ℝ) ≤ ε)
    {r : Fin m → ℕ} (π' : ∀ i : Fin m, Fin (r i + 1) → ℝ) (hmono' : ∀ i, Monotone (π' i))
    (hS' : ∀ i k, π' i k ∈ S) (hend0 : ∀ i, π' i 0 = π i.castSucc)
    (hend_last : ∀ i, π' i (Fin.last (r i)) = π i.succ) :
    ‖(∑ i : Fin m, partitionGermSum Ξ (π' i)) - partitionGermSum Ξ π‖ ≤
      K * sewingConst θ * ε ^ (θ - 1) * (ω (π 0, π (Fin.last m)) : ℝ) := by
  have hsew : 0 ≤ K * sewingConst θ := mul_nonneg hK (sewingConst_pos hθ).le
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, partitionGermSum_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hsew (Real.rpow_nonneg hε _)) (NNReal.coe_nonneg _)
  · let i0 : Fin m := ⟨0, hm⟩
    have h := norm_partitionGermSum_refinement_sub_le hω hθ hK hcob hm hmono hS
      π' hmono' hS' hend0 hend_last
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i0⟩
    have hsup : Finset.univ.sup' hne (fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ)) ≤ ε :=
      Finset.sup'_le hne _ fun i _ ↦ hmesh i
    have hsup0 : 0 ≤ Finset.univ.sup' hne (fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ)) :=
      (NNReal.coe_nonneg (ω (π i0.castSucc, π i0.succ))).trans
        (Finset.le_sup' (fun i : Fin m ↦ (ω (π i.castSucc, π i.succ) : ℝ)) (Finset.mem_univ i0))
    refine (h.1.trans h.2).trans ?_; gcongr
end GreedyControl

section DyadicConvex
variable {E : Type*} [SeminormedAddCommGroup E] {S : Set ℝ} (hS : Convex ℝ S)
  {Ξ : ℝ × ℝ → E} {K θ s t : ℝ}
  (hcob : ∀ ⦃u v w : ℝ⦄, u ∈ S → v ∈ S → w ∈ S → u ≤ v → v ≤ w →
    ‖germCoboundary Ξ (u, v, w)‖ ≤ K * (w - u) ^ θ)
  (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t)
include hS hcob hs ht hst in
/-- One-step dyadic geometric contraction under $\|(\delta \Xi)(u, v, w)\| \le K (w - u)^\theta$ on
a convex set $S \subseteq \mathbb{R}$. -/
theorem norm_dyadicGermSum_sub_succ_le (n : ℕ) :
    ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + 1) Ξ (s, t)‖ ≤
      K * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  have hIcc : Set.Icc s t ⊆ S := hS.ordConnected.out hs ht
  rw [dyadicGermSum_sub_succ_eq_sum_germCoboundary]
  have hterm : ∀ k : Fin (2 ^ n), ‖germCoboundary Ξ (dyadicInterpNode n s t k.castSucc,
      (dyadicInterpNode n s t k.castSucc + dyadicInterpNode n s t k.succ) / 2,
      dyadicInterpNode n s t k.succ)‖ ≤ K * ((t - s) / (2 : ℝ) ^ n) ^ θ := fun k ↦ by
    have hu := dyadicInterpNode_mem_Icc n hst k.castSucc
    have hw := dyadicInterpNode_mem_Icc n hst k.succ
    simpa only [dyadicInterpNode_succ_sub_castSucc n s t k] using
      hcob (hIcc hu) (hIcc ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩) (hIcc hw)
        (by linarith [monotone_dyadicInterpNode n hst (Fin.castSucc_le_succ k)])
        (by linarith [monotone_dyadicInterpNode n hst (Fin.castSucc_le_succ k)])
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, Real.div_rpow (sub_nonneg.mpr hst) (by positivity)]
  have hpow_eq : ((2 : ℝ) ^ n) / (((2 : ℝ) ^ n) ^ θ) = ((2 : ℝ) ^ (1 - θ)) ^ n := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
      ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n, ← Real.rpow_mul zero_le_two]; congr 1; ring
  exact le_of_eq (by rw [← hpow_eq]; ring)

include hS hcob hs ht hst in
/-- Multi-step dyadic Cauchy bound for $n \le m$ under $\|(\delta \Xi)(u, v, w)\| \le
K (w - u)^\theta$ on convex $S$. -/
theorem norm_dyadicGermSum_sub_le (hθ : 1 < θ) (hK : 0 ≤ K) {n m : ℕ} (hnm : n ≤ m) :
    ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum m Ξ (s, t)‖ ≤
      (K / (1 - (2 : ℝ) ^ (1 - θ))) * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  set r : ℝ := (2 : ℝ) ^ (1 - θ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have h1mr : 0 < 1 - r := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have htel : ∀ d : ℕ, ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + d) Ξ (s, t)‖ ≤
      K * (t - s) ^ θ * r ^ n * ∑ j ∈ Finset.range d, r ^ j := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      calc ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + d + 1) Ξ (s, t)‖
          = ‖(dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + d) Ξ (s, t)) +
              (dyadicGermSum (n + d) Ξ (s, t) - dyadicGermSum (n + d + 1) Ξ (s, t))‖ := by
            congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans
            (add_le_add ih (norm_dyadicGermSum_sub_succ_le hS hcob hs ht hst (n + d)))
        _ = K * (t - s) ^ θ * r ^ n * ∑ j ∈ Finset.range (d + 1), r ^ j := by
          rw [Finset.sum_range_succ, pow_add]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hgeom : ∑ j ∈ Finset.range d, r ^ j ≤ 1 / (1 - r) :=
    (le_div_iff₀ h1mr).mpr (by linarith [geom_sum_mul_neg r d, pow_nonneg hr_pos.le d])
  have hts0 : 0 ≤ K * (t - s) ^ θ * r ^ n := by have := sub_nonneg.mpr hst; positivity
  exact (htel d).trans ((mul_le_mul_of_nonneg_left hgeom hts0).trans_eq (by ring))

include hS hcob hs ht hst in
/-- One-step dyadic geometric contraction in explicit $2^{-n(\theta - 1)}$ form on convex $S$. -/
theorem norm_dyadicGermSum_sub_succ_le_rpow (n : ℕ) :
    ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + 1) Ξ (s, t)‖ ≤
      K * (t - s) ^ θ * (2 : ℝ) ^ (-(n : ℝ) * (θ - 1)) :=
  rpow_one_sub_pow_eq_rpow_neg_mul θ n ▸ norm_dyadicGermSum_sub_succ_le hS hcob hs ht hst n

include hS hcob hs ht hst in
/-- Multi-step dyadic Cauchy bound in explicit $2^{-n(\theta - 1)}$ form for $n \le m$ on convex
$S$. -/
theorem norm_dyadicGermSum_sub_le_rpow (hθ : 1 < θ) (hK : 0 ≤ K) {n m : ℕ} (hnm : n ≤ m) :
    ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum m Ξ (s, t)‖ ≤
      (K / (1 - (2 : ℝ) ^ (1 - θ))) * (t - s) ^ θ * (2 : ℝ) ^ (-(n : ℝ) * (θ - 1)) :=
  rpow_one_sub_pow_eq_rpow_neg_mul θ n ▸ norm_dyadicGermSum_sub_le hS hcob hs ht hst hθ hK hnm

include hS hcob hs ht hst in
/-- Under $\|(\delta \Xi)(u, v, w)\| \le K (w - u)^\theta$ ($\theta > 1$) on convex $S$,
$(\mathcal{D}_n \Xi(s, t))_{n \ge 0}$ is Cauchy for $s \le t$ in $S$. -/
theorem cauchySeq_dyadicGermSum_of_rpow_sub_le (hθ : 1 < θ) :
    CauchySeq (fun n ↦ dyadicGermSum n Ξ (s, t)) :=
  cauchySeq_of_le_geometric ((2 : ℝ) ^ (1 - θ)) (K * (t - s) ^ θ)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)) fun n ↦ by
      rw [dist_eq_norm]; exact norm_dyadicGermSum_sub_succ_le hS hcob hs ht hst n
end DyadicConvex

section AdditivityWitnesses
/-- Non-tautology witness: constant $1$ is not ordered-additive on $[0, 1]$. -/
theorem not_isOrderedAdditiveOn_const_one_Icc :
    ¬ IsOrderedAdditiveOn (Function.const (ℝ × ℝ) (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ one_ne_zero (h.diag_eq_zero ⟨le_rfl, zero_le_one⟩)

/-- Non-tautology witness on $\mathbb{R}$: `timeControl` is ordered-additive on $[0, 1]$ without
being Chasles-additive on $[0, 1]$. -/
theorem isOrderedAdditiveOn_sub_max_Icc_and_not_isChaslesAdditiveOn :
    IsOrderedAdditiveOn (fun st : ℝ × ℝ ↦ (timeControl st : ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      ¬ IsChaslesAdditiveOn (fun st : ℝ × ℝ ↦ (timeControl st : ℝ)) (Set.Icc (0 : ℝ) 1) := by
  refine ⟨fun s u t _ _ _ hsu hut ↦ ?_, fun h ↦ ?_⟩
  · dsimp only; rw [timeControl_of_le hsu, timeControl_of_le hut,
      timeControl_of_le (hsu.trans hut)]; ring
  · have hswap := h.swap_eq_neg (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [timeControl_of_ge zero_le_one, NNReal.coe_zero, timeControl_of_le zero_le_one,
      sub_zero] at hswap; linarith

example : ∃ (T G : Type) (p : Preorder T) (g : AddCommGroup G) (S : Set T) (I : T × T → G),
    Nontrivial T ∧ Nontrivial G ∧ @IsOrderedAdditiveOn T G g p I S :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, Set.Icc 0 1, chordalIncrement id,
    inferInstance, inferInstance, isOrderedAdditiveOn_chordalIncrement id (Set.Icc 0 1)⟩

example : ∃ (T G : Type) (p : Preorder T) (g : AddCommGroup G) (S : Set T) (I : T × T → G),
    Nontrivial T ∧ Nontrivial G ∧ ¬ @IsOrderedAdditiveOn T G g p I S :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, Set.Icc 0 1, Function.const _ 1,
    inferInstance, inferInstance, not_isOrderedAdditiveOn_const_one_Icc⟩

example : ∃ (T G : Type) (g : AddCommGroup G) (S : Set T) (I : T × T → G),
    Nontrivial T ∧ Nontrivial G ∧ @IsChaslesAdditiveOn T G g I S :=
  ⟨ℝ, ℝ, inferInstance, Set.Icc 0 1, chordalIncrement id,
    inferInstance, inferInstance, isChaslesAdditiveOn_chordalIncrement id (Set.Icc 0 1)⟩

example : ∃ (T G : Type) (g : AddCommGroup G) (S : Set T) (I : T × T → G),
    Nontrivial T ∧ Nontrivial G ∧ ¬ @IsChaslesAdditiveOn T G g I S :=
  ⟨ℝ, ℝ, inferInstance, Set.Icc 0 1, fun st ↦ (timeControl st : ℝ),
    inferInstance, inferInstance, isOrderedAdditiveOn_sub_max_Icc_and_not_isChaslesAdditiveOn.2⟩
end AdditivityWitnesses

section TimeControlContinuity
/-- Global continuity of the Euclidean time control `RoughPath.timeControl` on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] theorem continuous_timeControl : Continuous timeControl := by
  rw [timeControl_def]
  exact continuous_real_toNNReal.comp (continuous_snd.sub continuous_fst)
end TimeControlContinuity

end RoughPath
