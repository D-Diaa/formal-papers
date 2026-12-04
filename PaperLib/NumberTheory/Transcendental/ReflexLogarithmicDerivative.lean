module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Colmez Class-Function Pairings, Reflex CM Types, and Spectral Averaging

Finite-group representation-theoretic core of Colmez's period theory for CM abelian varieties
(Colmez 1993, *Ann. of Math.* (2) **138**, 625–683) and $2^g$-averaging to Mackey induced
characters (Gross 1978, *Invent. Math.* **45**, AGHMP 2018, *Ann. of Math.* (2) **187**).
-/
@[expose] public section
namespace NumberTheory.Transcendental.ReflexLog
/-! ### 1. Central CM Involutions, CM Subgroups, and Galois CM Coset Types -/
/-- Central involution predicate `c * c = 1 ∧ c ≠ 1 ∧ ∀ g, c * g = g * c`. -/
def IsCentralInvolution {G : Type*} [Group G] (c : G) : Prop :=
  c * c = 1 ∧ c ≠ 1 ∧ ∀ g : G, c * g = g * c
/-- Inversion and left-multiplication/quotient involutivity of a central involution. -/
theorem IsCentralInvolution.inv_and_involutive {G : Type*} [Group G] {c : G} (hc :
    IsCentralInvolution c) : c⁻¹ = c ∧ (∀ g : G, c * (c * g) = g) ∧ ∀ (H : Subgroup G) (q : G ⧸ H),
    c • (c • q) = q :=
  ⟨inv_eq_of_mul_eq_one_right hc.1, fun g => by rw [← mul_assoc, hc.1, one_mul],
    fun _ q => by rw [← mul_smul, hc.1, one_smul]⟩
/-- CM subgroup predicate `IsCentralInvolution c ∧ c ∉ H`. -/
def IsCMSubgroup {G : Type*} [Group G] (c : G) (H : Subgroup G) : Prop := IsCentralInvolution c ∧ c
    ∉ H
/-- Left action of `c` on `G ⧸ H` is fixed-point-free whenever `IsCMSubgroup c H`. -/
theorem IsCMSubgroup.smul_ne_self {G : Type*} [Group G] {c : G} {H : Subgroup G} (hCM :
    IsCMSubgroup c H) (q : G ⧸ H) : c • q ≠ q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    intro heq
    have hm : x⁻¹ * (c * x) ∈ H := QuotientGroup.eq.mp heq.symm
    exact hCM.2 (by rwa [hCM.1.2.2 x, ← mul_assoc, inv_mul_cancel, one_mul] at hm)
/-- Image of `Φ : Finset (G ⧸ H)` under complex conjugation `q ↦ c • q`. -/
def conjCosets {G : Type*} [Group G] (c : G) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset
    (G ⧸ H)) : Finset (G ⧸ H) := Φ.image (fun q => c • q)
/-- Membership in `conjCosets c H Φ` for a central involution `c`. -/
@[scoped simp] theorem mem_conjCosets_iff {G : Type*} [Group G] {c : G} (hc : IsCentralInvolution
    c) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (q : G ⧸ H) : q ∈ conjCosets c
    H Φ ↔ c • q ∈ Φ := by
  simp only [conjCosets, Finset.mem_image]
  exact ⟨fun ⟨r, hr, hq⟩ => hq ▸ (hc.inv_and_involutive.2.2 H r).symm ▸ hr,
    fun hcq => ⟨c • q, hcq, hc.inv_and_involutive.2.2 H q⟩⟩
/-- Cardinality preservation and involutivity of `conjCosets c H`. -/
theorem card_and_conjCosets_idem {G : Type*} [Group G] {c : G} (hc : IsCentralInvolution c) (H :
    Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : (conjCosets c H Φ).card = Φ.card ∧
    conjCosets c H (conjCosets c H Φ) = Φ :=
  ⟨Finset.card_image_of_injective Φ fun _ _ h => by
      simpa only [hc.inv_and_involutive.2.2 H] using congrArg (fun r : G ⧸ H => c • r) h,
    Finset.ext fun _ => by simp [hc, hc.inv_and_involutive.2.2 H]⟩
/-- CM coset type predicate partitioning `G ⧸ H` into disjoint `Φ` and `conjCosets c H Φ`. -/
def IsCMCosetType {G : Type*} [Group G] [Fintype G] (c : G) (H : Subgroup G) [DecidablePred (· ∈
    H)] (Φ : Finset (G ⧸ H)) : Prop :=
  IsCMSubgroup c H ∧ Disjoint Φ (conjCosets c H Φ) ∧ Φ ∪ conjCosets c H Φ = Finset.univ
/-- Decidability of `IsCMCosetType` on a finite group. -/
scoped instance instDecidableIsCMCosetType {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c :
    G) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : Decidable (IsCMCosetType c H
    Φ) :=
  inferInstanceAs (Decidable (((c * c = 1 ∧ c ≠ 1 ∧ ∀ g : G, c * g = g * c) ∧ c ∉ H) ∧
    Disjoint Φ (conjCosets c H Φ) ∧ Φ ∪ conjCosets c H Φ = Finset.univ))
/-- Complementation `c • q ∈ Φ ↔ q ∉ Φ`, half-index cardinality, positivity, and conjugation. -/
theorem IsCMCosetType.compl_card_and_conj {G : Type*} [Group G] [Fintype G] {c : G} {H : Subgroup
    G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) : (∀ q : G ⧸ H, c •
    q ∈ Φ ↔ q ∉ Φ) ∧ 2 * Φ.card = Fintype.card (G ⧸ H) ∧ 0 < Φ.card ∧ IsCMCosetType c H (conjCosets
    c H Φ) := by
  have hcompl : ∀ q : G ⧸ H, c • q ∈ Φ ↔ q ∉ Φ := fun q => by
    rw [← mem_conjCosets_iff hΦ.1.1]
    exact ⟨fun hcq hq => Finset.disjoint_left.mp hΦ.2.1 hq hcq,
      fun hnq => (Finset.mem_union.mp (hΦ.2.2 ▸ Finset.mem_univ q)).resolve_left hnq⟩
  have hu := congrArg Finset.card hΦ.2.2
  rw [Finset.card_union_of_disjoint hΦ.2.1, (card_and_conjCosets_idem hΦ.1.1 H Φ).1,
    Finset.card_univ, ← two_mul] at hu
  have hp : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
  refine ⟨hcompl, hu, by omega, hΦ.1,
    (card_and_conjCosets_idem hΦ.1.1 H Φ).2.symm ▸ hΦ.2.1.symm, ?_⟩
  rw [(card_and_conjCosets_idem hΦ.1.1 H Φ).2, Finset.union_comm]
  exact hΦ.2.2
/-! ### 2. Preimage Lifts, Stabilizer Duality, Reflex CM Types, and Double-Reflex Primitivity -/
/-- Preimage lift `Φ̃ ⊆ G` of `Φ : Finset (G ⧸ H)` under `G → G ⧸ H`. -/
def cosetLift {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ :
    Finset (G ⧸ H)) : Finset G := Finset.univ.filter (fun g : G => (g : G ⧸ H) ∈ Φ)
/-- Membership in `cosetLift H Φ`. -/
@[scoped simp] theorem mem_cosetLift_iff {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (g : G) : g ∈ cosetLift H Φ ↔ (g : G ⧸ H) ∈ Φ :=
    by simp [cosetLift]
/-- Pointwise complementation `c * g ∈ cosetLift H Φ ↔ g ∉ cosetLift H Φ`. -/
theorem IsCMCosetType.mul_left_mem_cosetLift_iff {G : Type*} [Group G] [Fintype G] {c : G} {H :
    Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) (g : G) : c
    * g ∈ cosetLift H Φ ↔ g ∉ cosetLift H Φ := by
  rw [mem_cosetLift_iff, mem_cosetLift_iff]
  exact hΦ.compl_card_and_conj.1 (g : G ⧸ H)
/-- Pointwise `c`-complementation on `cosetLift H Φ` implies `IsCMCosetType c H Φ`. -/
theorem isCMCosetType_of_cosetLift_compl {G : Type*} [Group G] [Fintype G] {c : G} {H : Subgroup G}
    [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hCM : IsCMSubgroup c H) (hcomp : ∀ g : G, c * g ∈
    cosetLift H Φ ↔ g ∉ cosetLift H Φ) : IsCMCosetType c H Φ := by
  refine ⟨hCM, Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_, ?_⟩
  · rw [mem_conjCosets_iff hCM.1] at hq₂
    induction q using QuotientGroup.induction_on with
    | H g => exact (hcomp g).mp ((mem_cosetLift_iff H Φ (c * g)).mpr hq₂)
               ((mem_cosetLift_iff H Φ g).mpr hq₁)
  · ext q
    simp only [Finset.mem_union, mem_conjCosets_iff hCM.1, Finset.mem_univ, iff_true]
    induction q using QuotientGroup.induction_on with
    | H g =>
      by_cases hg : g ∈ cosetLift H Φ
      · exact Or.inl ((mem_cosetLift_iff H Φ g).mp hg)
      · exact Or.inr ((mem_cosetLift_iff H Φ (c * g)).mp ((hcomp g).mpr hg))
/-- Partition and coset-fiber cardinality laws for `cosetLift H Φ`. -/
theorem IsCMCosetType.cosetLift_partition_and_card {G : Type*} [Group G] [Fintype G] [DecidableEq
    G] {c : G} {H : Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c
    H Φ) : Disjoint (cosetLift H Φ) ((cosetLift H Φ).image (fun g => c * g)) ∧ cosetLift H Φ ∪
    (cosetLift H Φ).image (fun g => c * g) = Finset.univ ∧ 2 * (cosetLift H Φ).card = Fintype.card
    G ∧ (cosetLift H Φ).card = Φ.card * Fintype.card H := by
  have hc := hΦ.1.1
  have himg : (cosetLift H Φ).image (fun g => c * g) = cosetLift H (conjCosets c H Φ) := by
    ext g
    simp only [Finset.mem_image, mem_cosetLift_iff, mem_conjCosets_iff hc]
    refine ⟨?_, fun hcg => ⟨c * g, hcg, hc.inv_and_involutive.2.1 g⟩⟩
    rintro ⟨x, hx, rfl⟩
    change c • (c • (x : G ⧸ H)) ∈ Φ
    rwa [hc.inv_and_involutive.2.2 H]
  have hdisj : Disjoint (cosetLift H Φ) ((cosetLift H Φ).image (fun g => c * g)) := by
    rw [himg, Finset.disjoint_left]
    exact fun g h1 h2 => Finset.disjoint_left.mp hΦ.2.1
      ((mem_cosetLift_iff H Φ g).mp h1) ((mem_cosetLift_iff H _ g).mp h2)
  have hunion : cosetLift H Φ ∪ (cosetLift H Φ).image (fun g => c * g) = Finset.univ := by
    rw [himg]
    refine Finset.ext fun g => ?_
    simp only [Finset.mem_union, mem_cosetLift_iff, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp (hΦ.2.2 ▸ Finset.mem_univ _)
  have hcard : 2 * (cosetLift H Φ).card = Fintype.card G := by
    have hu := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (mul_right_injective
      c), Finset.card_univ, ← two_mul] at hu
  have hLag : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup H
  refine ⟨hdisj, hunion, hcard, Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_⟩
  rw [hcard, hLag, ← hΦ.compl_card_and_conj.2.1, mul_assoc]
/-- Elementwise group inversion `S⁻¹ = {x⁻¹ | x ∈ S}` of `S : Finset G`. -/
def invFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Finset G := S.image (·⁻¹)
/-- Membership in `invFinset S`. -/
@[scoped simp] theorem mem_invFinset_iff {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (g :
    G) : g ∈ invFinset S ↔ g⁻¹ ∈ S := by
  simp only [invFinset, Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ (inv_inv x).symm ▸ hx, fun hg => ⟨g⁻¹, hg, inv_inv g⟩⟩
/-- Left stabilizer subgroup `{σ ∈ G | ∀ x, x ∈ S ↔ σ * x ∈ S}` of `S : Finset G`. -/
def leftStabilizer {G : Type*} [Group G] (S : Finset G) : Subgroup G :=
  ⟨⟨⟨{σ : G | ∀ x : G, x ∈ S ↔ σ * x ∈ S}, fun {a b} ha hb x => by
      rw [hb x, ha (b * x), mul_assoc]⟩, fun x => by simp⟩,
    fun {a} ha x => by simpa [mul_inv_cancel_left] using (ha (a⁻¹ * x)).symm⟩
/-- Right stabilizer subgroup `{σ ∈ G | ∀ x, x ∈ S ↔ x * σ ∈ S}` of `S : Finset G`. -/
def rightStabilizer {G : Type*} [Group G] (S : Finset G) : Subgroup G :=
  ⟨⟨⟨{σ : G | ∀ x : G, x ∈ S ↔ x * σ ∈ S}, fun {a b} ha hb x => by
      rw [ha x, hb (x * a), mul_assoc]⟩, fun x => by simp⟩,
    fun {a} ha x => by simpa [inv_mul_cancel_right] using (ha (x * a⁻¹)).symm⟩
/-- Stabilizer-inversion duality between `rightStabilizer` and `leftStabilizer`. -/
theorem stabilizer_invFinset_duality {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    rightStabilizer (invFinset S) = leftStabilizer S ∧ leftStabilizer (invFinset S) =
    rightStabilizer S := by
  have h1 : ∀ T : Finset G, rightStabilizer (invFinset T) = leftStabilizer T := fun T =>
    Subgroup.ext fun σ => ⟨fun hσ y => by
        simpa [mul_inv_rev] using ((rightStabilizer (invFinset T)).inv_mem hσ) y⁻¹,
      fun hσ x => by simpa [mul_inv_rev] using ((leftStabilizer T).inv_mem hσ) x⁻¹⟩
  have hinv2 : invFinset (invFinset S) = S := Finset.ext fun _ => by simp
  refine ⟨h1 S, ?_⟩
  rw [← h1 (invFinset S), hinv2]
/-- `H` is contained in `rightStabilizer (cosetLift H Φ)`. -/
theorem subgroup_le_rightStabilizer_cosetLift {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : H ≤ rightStabilizer (cosetLift H Φ) := by
  have hmul : ∀ {g h : G}, g ∈ cosetLift H Φ → h ∈ H → g * h ∈ cosetLift H Φ := fun {g h} hg hh =>
    (mem_cosetLift_iff H Φ (g * h)).mpr ((QuotientGroup.eq.mpr
      (by simpa [mul_inv_rev, mul_assoc] using H.inv_mem hh) :
        ((g * h : G) : G ⧸ H) = (g : G ⧸ H)) ▸ (mem_cosetLift_iff H Φ g).mp hg)
  exact fun _ hh _ => ⟨fun hx => hmul hx hh,
    fun hxh => by simpa [mul_assoc] using hmul hxh (H.inv_mem hh)⟩
/-- Primitivity predicate: `Φ` is a CM coset type whose preimage right stabilizer is `H`. -/
def IsPrimitiveCMCosetType {G : Type*} [Group G] [Fintype G] (c : G) (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : Prop :=
  IsCMCosetType c H Φ ∧ rightStabilizer (cosetLift H Φ) = H
/-- Reflex lift `Φ̃* = (Φ̃)⁻¹ ⊆ G`. -/
def reflexLift {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) [DecidablePred (·
    ∈ H)] (Φ : Finset (G ⧸ H)) : Finset G :=
  invFinset (cosetLift H Φ)
/-- Reflex subgroup `H* = leftStabilizer (cosetLift H Φ)` fixing the reflex CM field `E*`. -/
def reflexSubgroup {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ :
    Finset (G ⧸ H)) : Subgroup G := leftStabilizer (cosetLift H Φ)
/-- Decidability of membership in `reflexSubgroup H Φ`. -/
scoped instance instDecidablePredMemReflexSubgroup {G : Type*} [Group G] [Fintype G] [DecidableEq
    G] (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : DecidablePred (· ∈
    reflexSubgroup H Φ) :=
  fun σ => inferInstanceAs (Decidable (∀ x : G, x ∈ cosetLift H Φ ↔ σ * x ∈ cosetLift H Φ))
/-- Reflex CM coset type `Φ* : Finset (G ⧸ reflexSubgroup H Φ)`. -/
def reflexCosetType {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : Finset (G ⧸ reflexSubgroup H Φ) :=
  (reflexLift H Φ).image (fun g : G => (g : G ⧸ reflexSubgroup H Φ))
/-- Preimage saturation `cosetLift (reflexSubgroup H Φ) (reflexCosetType H Φ) = reflexLift H Φ`. -/
theorem cosetLift_reflexCosetType {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup
    G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : cosetLift (reflexSubgroup H Φ)
    (reflexCosetType H Φ) = reflexLift H Φ := by
  ext g
  simp only [mem_cosetLift_iff, reflexCosetType, Finset.mem_image]
  refine ⟨?_, fun hg => ⟨g, hg, rfl⟩⟩
  rintro ⟨u, hu, heq⟩
  have hmem : u⁻¹ * g ∈ rightStabilizer (reflexLift H Φ) :=
    (stabilizer_invFinset_duality (cosetLift H Φ)).1.symm ▸ QuotientGroup.eq.mp heq
  simpa [mul_assoc] using (hmem u).mp hu
/-- Every CM coset type induces a genuine primitive reflex CM coset type `(c, H*, Φ*)`. -/
theorem isPrimitiveCMCosetType_reflex {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G} {H
    : Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) :
    IsPrimitiveCMCosetType c (reflexSubgroup H Φ) (reflexCosetType H Φ) := by
  have hc := hΦ.1.1
  have hc_not : c ∉ reflexSubgroup H Φ := fun hc_mem => by
    have h1 := hc_mem 1
    have h2 := hΦ.mul_left_mem_cosetLift_iff 1
    tauto
  refine ⟨isCMCosetType_of_cosetLift_compl ⟨hc, hc_not⟩ fun g => ?_,
    (cosetLift_reflexCosetType H Φ).symm ▸ (stabilizer_invFinset_duality (cosetLift H Φ)).1⟩
  simp only [cosetLift_reflexCosetType, reflexLift, mem_invFinset_iff, mul_inv_rev,
    hc.inv_and_involutive.1, ← hc.2.2 g⁻¹]
  exact hΦ.mul_left_mem_cosetLift_iff g⁻¹
/-- Double-reflex containment `H ≤ H**` and Shimura–Taniyama primitivity duality `H** = H`. -/
theorem doubleReflexSubgroup_duality {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G} {H :
    Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) :
    reflexSubgroup (reflexSubgroup H Φ) (reflexCosetType H Φ) = rightStabilizer (cosetLift H Φ) ∧ H
    ≤ reflexSubgroup (reflexSubgroup H Φ) (reflexCosetType H Φ) ∧ (reflexSubgroup (reflexSubgroup H
    Φ) (reflexCosetType H Φ) = H ↔ IsPrimitiveCMCosetType c H Φ) := by
  have heq : reflexSubgroup (reflexSubgroup H Φ) (reflexCosetType H Φ) = rightStabilizer (cosetLift
      H Φ) := by
    rw [reflexSubgroup, cosetLift_reflexCosetType, reflexLift, (stabilizer_invFinset_duality
      (cosetLift H Φ)).2]
  exact ⟨heq, heq ▸ subgroup_le_rightStabilizer_cosetLift H Φ,
    heq ▸ ⟨fun h => ⟨hΦ, h⟩, And.right⟩⟩
/-! ### 3. Colmez's Centered Indicator, Class-Function Kernel, and Non-Abelian Reflex Identity -/
/-- Conjugacy invariance predicate `∀ h g, f (h * g * h⁻¹) = f g`. -/
def IsClassFunction {G : Type*} [Group G] {α : Type*} (f : G → α) : Prop :=
  ∀ h g : G, f (h * g * h⁻¹) = f g
/-- Oddness predicate `∀ g, f (c * g) = -f g` relative to `c : G`. -/
def IsOddFunction {G : Type*} [Group G] {α : Type*} [Neg α] (c : G) (f : G → α) : Prop :=
  ∀ g : G, f (c * g) = -f g
/-- Evenness predicate `∀ g, f (c * g) = f g` relative to `c : G`. -/
def IsEvenFunction {G : Type*} [Group G] {α : Type*} (c : G) (f : G → α) : Prop :=
  ∀ g : G, f (c * g) = f g
/-- Centered `{±1/2}`-valued indicator `ψ_S(x) = 1/2` on `S` and `-1/2` outside `S`. -/
noncomputable def centeredIndicator {G : Type*} [DecidableEq G] (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then 1 / 2 else -(1 / 2)
/-- Pointwise square `(ψ_S x)^2 = 1 / 4` and inversion law `ψ_{S⁻¹}(x) = ψ_S(x⁻¹)`. -/
theorem centeredIndicator_sq_and_invFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (x
    : G) : centeredIndicator S x ^ 2 = 1 / 4 ∧ centeredIndicator (invFinset S) x =
    centeredIndicator S x⁻¹ := by
  refine ⟨?_, by simp [centeredIndicator]⟩
  unfold centeredIndicator
  split_ifs
  all_goals norm_num
/-- Centered CM indicator `ψ_Φ : G → ℝ` attached to `(H, Φ)`. -/
noncomputable def psiPhi {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (x : G) : ℝ :=
  centeredIndicator (cosetLift H Φ) x
/-- Strict `c`-oddness `ψ_Φ(c * x) = -ψ_Φ(x)` and zero-mean `∑ x, ψ_Φ(x) = 0`. -/
theorem psiPhi_odd_and_sum_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G} {H :
    Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) :
    IsOddFunction c (psiPhi H Φ) ∧ (∑ x : G, psiPhi H Φ x) = 0 := by
  have hodd : IsOddFunction c (psiPhi H Φ) := fun x => by
    simp only [psiPhi, centeredIndicator, hΦ.mul_left_mem_cosetLift_iff]
    by_cases hx : x ∈ cosetLift H Φ
    all_goals simp [hx]
  have hre : (∑ x : G, psiPhi H Φ (c * x)) = ∑ x : G, psiPhi H Φ x :=
    Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun _ => rfl)
  have hneg : (∑ x : G, psiPhi H Φ (c * x)) = -(∑ x : G, psiPhi H Φ x) := by
    simp only [hodd _, Finset.sum_neg_distrib]
  exact ⟨hodd, by linarith⟩
/-- Centered right autocorrelation `C_S(g) = |G|⁻¹ * ∑ x, ψ_S(x) * ψ_S(x * g)`. -/
noncomputable def rightAutocorr {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) (g
    : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x : G, centeredIndicator S x * centeredIndicator S (x * g)
/-- Integer-sign sum formula for `rightAutocorr S g`. -/
theorem rightAutocorr_eq_sum_int {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (g : G) : rightAutocorr S g = (4 * (Fintype.card G : ℝ))⁻¹ * ((∑ x : G, (if x ∈ S then (1 : ℤ)
    else -1) * (if x * g ∈ S then 1 else -1) : ℤ) : ℝ) := by
  have hsgn : ∀ y : G, centeredIndicator S y = (1 / 2 : ℝ) * ((if y ∈ S then (1 : ℤ) else -1 : ℤ) :
      ℝ) := fun y => by
    unfold centeredIndicator
    split_ifs
    all_goals norm_num
  simp only [rightAutocorr, hsgn, Int.cast_sum, Int.cast_mul]
  have hpull : (∑ x : G, (1 / 2 : ℝ) * ((if x ∈ S then (1 : ℤ) else -1 : ℤ) : ℝ) * ((1 / 2 : ℝ) *
      ((if x * g ∈ S then (1 : ℤ) else -1 : ℤ) : ℝ))) = (1 / 4 : ℝ) * ∑ x : G, ((if x ∈ S then (1 :
      ℤ) else -1 : ℤ) : ℝ) * ((if x * g ∈ S then (1 : ℤ) else -1 : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull, ← mul_assoc, mul_inv]
  ring
/-- Identity value `rightAutocorr S 1 = 1 / 4` and inversion symmetry `C_S(g⁻¹) = C_S(g)`. -/
theorem rightAutocorr_one_and_inv {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (g : G) : rightAutocorr S 1 = 1 / 4 ∧ rightAutocorr S g⁻¹ = rightAutocorr S g := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ∀ x : G, centeredIndicator S x * centeredIndicator S x = 1 / 4 := fun x => by
    rw [← sq, (centeredIndicator_sq_and_invFinset S x).1]
  refine ⟨?_, ?_⟩
  · simp only [rightAutocorr, mul_one, hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · unfold rightAutocorr
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun y => ?_).symm
    change centeredIndicator S y * centeredIndicator S (y * g) = centeredIndicator S (y * g) *
      centeredIndicator S (y * g * g⁻¹)
    rw [mul_inv_cancel_right, mul_comm]
/-- Conjugacy-projected Colmez autocorrelation kernel `K_S(g) = |G|⁻¹ * ∑ z, C_S(z * g * z⁻¹)`. -/
noncomputable def colmezKernel {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) (g
    : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ z : G, rightAutocorr S (z * g * z⁻¹)
/-- Expanded double-sum formula for `colmezKernel S g`. -/
theorem colmezKernel_eq_double_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (g : G) : colmezKernel S g = ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ z : G, ∑ x : G, centeredIndicator
    S x * centeredIndicator S (x * (z * g * z⁻¹)) := by
  simp only [colmezKernel, rightAutocorr, ← Finset.mul_sum, ← mul_assoc, sq, mul_inv]
/-- Conjugacy invariance, identity value `1 / 4`, and inversion symmetry of `colmezKernel S`. -/
theorem colmezKernel_class_one_inv {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G)
    (g : G) : IsClassFunction (colmezKernel S) ∧ colmezKernel S 1 = 1 / 4 ∧ colmezKernel S g⁻¹ =
    colmezKernel S g := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun h u => ?_, ?_, ?_⟩
  · unfold colmezKernel
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun z => ?_
    change rightAutocorr S (z * (h * u * h⁻¹) * z⁻¹) = rightAutocorr S ((z * h) * u * (z * h)⁻¹)
    simp only [mul_inv_rev, mul_assoc]
  · simp only [colmezKernel, mul_one, mul_inv_cancel, (rightAutocorr_one_and_inv S 1).1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · unfold colmezKernel
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show z * g⁻¹ * z⁻¹ = (z * g * z⁻¹)⁻¹ by simp [mul_inv_rev, mul_assoc],
      (rightAutocorr_one_and_inv S _).2]
/-- Exact non-abelian reflex identity `colmezKernel (invFinset S) g = colmezKernel S g`. -/
@[scoped simp] theorem colmezKernel_invFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S
    : Finset G) (g : G) : colmezKernel (invFinset S) g = colmezKernel S g := by
  rw [← (colmezKernel_class_one_inv S g).2.2, colmezKernel_eq_double_sum,
    colmezKernel_eq_double_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x =>
    (Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun w => ?_).symm
  change centeredIndicator S x⁻¹ * centeredIndicator S (x⁻¹ * (w * g⁻¹ * w⁻¹)) = centeredIndicator
    (invFinset S) x * centeredIndicator (invFinset S) (x * (x⁻¹ * w * g * (x⁻¹ * w)⁻¹))
  rw [(centeredIndicator_sq_and_invFinset S x).2, (centeredIndicator_sq_and_invFinset S _).2]
  congr 2
  simp [mul_inv_rev, mul_assoc]
/-- Colmez CM class-function kernel `K_Φ : G → ℝ` attached to `(H, Φ)`. -/
noncomputable def cmKernel {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (g : G) : ℝ :=
  colmezKernel (cosetLift H Φ) g
/-- Value `1 / 4` at `1`, strict `c`-oddness, and value `-1 / 4` at `c` of `cmKernel H Φ`. -/
theorem cmKernel_one_odd_and_centralInv {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G}
    {H : Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) :
    cmKernel H Φ 1 = 1 / 4 ∧ IsOddFunction c (cmKernel H Φ) ∧ cmKernel H Φ c = -(1 / 4) := by
  have hc := hΦ.1.1
  have h1 : cmKernel H Φ 1 = 1 / 4 := (colmezKernel_class_one_inv (cosetLift H Φ) 1).2.1
  have hodd : IsOddFunction c (cmKernel H Φ) := fun g => by
    rw [cmKernel, cmKernel, colmezKernel_eq_double_sum, colmezKernel_eq_double_sum]
    have hinner : ∀ z x : G, centeredIndicator (cosetLift H Φ) (x * (z * (c * g) * z⁻¹)) =
        -centeredIndicator (cosetLift H Φ) (x * (z * g * z⁻¹)) := fun z x => by
      have hcomm : x * (z * (c * g) * z⁻¹) = c * (x * (z * g * z⁻¹)) := by
        rw [← mul_assoc z c g, ← hc.2.2 z]
        simp only [mul_assoc]
        rw [← mul_assoc x c _, ← hc.2.2 x, mul_assoc]
      exact hcomm ▸ (psiPhi_odd_and_sum_zero hΦ).1 (x * (z * g * z⁻¹))
    simp only [hinner, mul_neg, Finset.sum_neg_distrib]
  exact ⟨h1, hodd, by simpa [h1] using hodd 1⟩
/-- **Colmez Non-Abelian Reflex Kernel Identity** (Colmez 1993, Proposition I.2.4). -/
theorem cmKernel_reflex {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (g : G) : cmKernel (reflexSubgroup H Φ)
    (reflexCosetType H Φ) g = cmKernel H Φ g := by
  rw [cmKernel, cosetLift_reflexCosetType, reflexLift, colmezKernel_invFinset, cmKernel]
/-- Normalized Haar pairing `|G|⁻¹ * ∑ g : G, cmKernel H Φ g * L g` against `L : G → ℂ`. -/
noncomputable def colmezPairing {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (L : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (cmKernel H Φ g : ℂ) * L g
/-- Against any class function `L : G → ℂ`, `colmezPairing` equals the `rightAutocorr` pairing. -/
theorem colmezPairing_eq_rightAutocorr_pairing {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H
    : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) {L : G → ℂ} (hL : IsClassFunction L)
    : colmezPairing H Φ L = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (rightAutocorr (cosetLift H Φ) g : ℂ)
    * L g := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold colmezPairing cmKernel colmezKernel
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreindex : ∀ z : G, (∑ x : G, (rightAutocorr (cosetLift H Φ) (z * x * z⁻¹) : ℂ) * L x) = ∑ u
      : G, (rightAutocorr (cosetLift H Φ) u : ℂ) * L u := fun z =>
    Fintype.sum_equiv (MulAut.conj z).toEquiv _ _ fun x => by
      change (rightAutocorr (cosetLift H Φ) (z * x * z⁻¹) : ℂ) * L x = (rightAutocorr (cosetLift H
        Φ) (z * x * z⁻¹) : ℂ) * L (z * x * z⁻¹)
      rw [hL z x]
  simp only [hreindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]
/-- **Colmez Reflex Period/Height Invariance** (Colmez 1993, Theorem II.2.10). -/
theorem colmezPairing_reflex {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (L : G → ℂ) : colmezPairing (reflexSubgroup H Φ)
    (reflexCosetType H Φ) L = colmezPairing H Φ L := by
  simp only [colmezPairing, cmKernel_reflex]
/-- Adding any `c`-even function `E : G → ℂ` leaves `colmezPairing` unchanged. -/
theorem colmezPairing_add_even {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G} {H :
    Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) (L E : G →
    ℂ) (hE : IsEvenFunction c E) : colmezPairing H Φ (fun g => L g + E g) = colmezPairing H Φ L :=
    by
  let S : ℂ := ∑ g : G, (cmKernel H Φ g : ℂ) * E g
  have hre : (∑ g : G, (cmKernel H Φ (c * g) : ℂ) * E (c * g)) = S :=
    Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun _ => rfl)
  have hneg : (∑ g : G, (cmKernel H Φ (c * g) : ℂ) * E (c * g)) = -S := by
    simp only [S, (cmKernel_one_odd_and_centralInv hΦ).2.1 _, hE _, Complex.ofReal_neg, neg_mul,
      Finset.sum_neg_distrib]
  have hS0 : S = 0 := CharZero.eq_neg_self_iff.mp (hre.symm.trans hneg)
  unfold colmezPairing
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]
  change (∑ x : G, (cmKernel H Φ x : ℂ) * L x) + S = ∑ x : G, (cmKernel H Φ x : ℂ) * L x
  rw [hS0, add_zero]
/-! ### 4. Galois Translation, Conjugation, Complex Conjugation, and Inflation Invariance -/
/-- Left Galois translation `τ • Φ` of `Φ : Finset (G ⧸ H)` by `τ : G`. -/
def translateCosets {G : Type*} [Group G] (τ : G) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ :
    Finset (G ⧸ H)) : Finset (G ⧸ H) := Φ.image (fun q => τ • q)
/-- Membership in `cosetLift H (translateCosets τ H Φ)`. -/
@[scoped simp] theorem mem_cosetLift_translateCosets {G : Type*} [Group G] [Fintype G] (τ : G) (H :
    Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (y : G) : y ∈ cosetLift H
    (translateCosets τ H Φ) ↔ τ⁻¹ * y ∈ cosetLift H Φ := by
  simp only [mem_cosetLift_iff, translateCosets, Finset.mem_image]
  refine ⟨?_, fun hy => ⟨((τ⁻¹ * y : G) : G ⧸ H), hy, smul_inv_smul τ (y : G ⧸ H)⟩⟩
  rintro ⟨q, hq, heq⟩
  exact (show ((τ⁻¹ * y : G) : G ⧸ H) = q by
    change τ⁻¹ • (y : G ⧸ H) = q
    rw [← heq, inv_smul_smul]) ▸ hq
/-- Left translation `translateCosets τ H Φ` preserves `IsCMCosetType`. -/
theorem isCMCosetType_translateCosets {G : Type*} [Group G] [Fintype G] {c : G} {H : Subgroup G}
    [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) (τ : G) : IsCMCosetType
    c H (translateCosets τ H Φ) :=
  isCMCosetType_of_cosetLift_compl hΦ.1 fun g => by
    rw [mem_cosetLift_translateCosets, mem_cosetLift_translateCosets, ← mul_assoc, ← hΦ.1.1.2.2
      τ⁻¹, mul_assoc]
    exact hΦ.mul_left_mem_cosetLift_iff (τ⁻¹ * g)
/-- Left translation and complex-conjugation invariance of `cmKernel` and `colmezPairing`. -/
theorem cmKernel_and_pairing_translate_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G] (τ c
    : G) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (g : G) (L : G → ℂ) :
    cmKernel H (translateCosets τ H Φ) g = cmKernel H Φ g ∧ cmKernel H (conjCosets c H Φ) g =
    cmKernel H Φ g ∧ colmezPairing H (translateCosets τ H Φ) L = colmezPairing H Φ L ∧
    colmezPairing H (conjCosets c H Φ) L = colmezPairing H Φ L := by
  have htr : ∀ σ u : G, cmKernel H (translateCosets σ H Φ) u = cmKernel H Φ u := fun σ u => by
    have hauto : ∀ v : G, rightAutocorr (cosetLift H (translateCosets σ H Φ)) v = rightAutocorr
        (cosetLift H Φ) v := fun v => by
      unfold rightAutocorr
      congr 1
      refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun x => ?_).symm
      change centeredIndicator (cosetLift H Φ) x * centeredIndicator (cosetLift H Φ) (x * v) =
        centeredIndicator (cosetLift H (translateCosets σ H Φ)) (σ * x) * centeredIndicator
        (cosetLift H (translateCosets σ H Φ)) (σ * x * v)
      simp only [centeredIndicator, mem_cosetLift_translateCosets, inv_mul_cancel_left, mul_assoc]
    simp only [cmKernel, colmezKernel, hauto]
  have hconj : conjCosets c H Φ = translateCosets c H Φ := rfl
  exact ⟨htr τ g, hconj ▸ htr c g, by simp only [colmezPairing, htr τ],
    by simp only [colmezPairing, hconj, htr c]⟩
/-- Conjugating `S ⊆ G` to `σ S σ⁻¹` leaves `colmezKernel` identically unchanged. -/
theorem colmezKernel_image_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G) (S :
    Finset G) (g : G) : colmezKernel (S.image (fun x => σ * x * σ⁻¹)) g = colmezKernel S g := by
  have hind : ∀ y : G, centeredIndicator (S.image (fun x => σ * x * σ⁻¹)) y = centeredIndicator S
      (σ⁻¹ * y * σ) := fun y => by
    have hm : y ∈ S.image (fun x => σ * x * σ⁻¹) ↔ σ⁻¹ * y * σ ∈ S := by
      simp only [Finset.mem_image]
      refine ⟨?_, fun hy => ⟨σ⁻¹ * y * σ, hy, by simp [mul_assoc]⟩⟩
      rintro ⟨x, hx, rfl⟩
      simpa [mul_assoc] using hx
    simp only [centeredIndicator, hm]
  have hauto : ∀ u : G, rightAutocorr (S.image (fun x => σ * x * σ⁻¹)) u = rightAutocorr S (σ⁻¹ * u
      * σ) := fun u => by
    unfold rightAutocorr
    congr 1
    refine (Fintype.sum_equiv (MulAut.conj σ).toEquiv _ _ fun x => ?_).symm
    change centeredIndicator S x * centeredIndicator S (x * (σ⁻¹ * u * σ)) = centeredIndicator
      (S.image (fun t => σ * t * σ⁻¹)) (σ * x * σ⁻¹) * centeredIndicator (S.image (fun t => σ * t *
      σ⁻¹)) (σ * x * σ⁻¹ * u)
    rw [hind, hind]
    congr 2
    all_goals simp [mul_assoc]
  unfold colmezKernel
  congr 1
  simp only [hauto]
  refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun w => ?_).symm
  change rightAutocorr S (w * g * w⁻¹) = rightAutocorr S (σ⁻¹ * ((σ * w) * g * (σ * w)⁻¹) * σ)
  congr 1
  simp [mul_inv_rev, mul_assoc]
/-- Pullback CM subgroup `π⁻¹(H)` along a group homomorphism `π : G' →* G`. -/
def inflatedSubgroup {G' G : Type*} [Group G'] [Group G] (π : G' →* G) (H : Subgroup G) : Subgroup
    G' := H.comap π
/-- Decidability of membership in `inflatedSubgroup π H`. -/
scoped instance instDecidablePredMemInflatedSubgroup {G' G : Type*} [Group G'] [Group G] (π : G' →*
    G) (H : Subgroup G) [DecidablePred (· ∈ H)] : DecidablePred (· ∈ inflatedSubgroup π H) := fun
    g' => inferInstanceAs (Decidable (π g' ∈ H))
/-- Pullback CM coset type `π* Φ` on `G' ⧸ inflatedSubgroup π H`. -/
def inflatedCosetType {G' G : Type*} [Group G'] [Fintype G'] [Group G] (π : G' →* G) (H : Subgroup
    G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) : Finset (G' ⧸ inflatedSubgroup π H) :=
  (Finset.univ.filter (fun g' : G' => (π g' : G ⧸ H) ∈ Φ)).image
    (fun g' : G' => (g' : G' ⧸ inflatedSubgroup π H))
/-- Preimage lift of `inflatedCosetType π H Φ` is `{g' : G' | π g' ∈ cosetLift H Φ}`. -/
@[scoped simp] theorem cosetLift_inflatedCosetType {G' G : Type*} [Group G'] [Fintype G'] [Group G]
    [Fintype G] [DecidableEq G] (π : G' →* G) (H : Subgroup G) [DecidablePred (· ∈ H)] (Φ : Finset
    (G ⧸ H)) : cosetLift (inflatedSubgroup π H) (inflatedCosetType π H Φ) = Finset.univ.filter (fun
    g' : G' => π g' ∈ cosetLift H Φ) := by
  ext g'
  simp only [mem_cosetLift_iff, inflatedCosetType, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun hg' => ⟨g', hg', rfl⟩⟩
  rintro ⟨u', hu', heq⟩
  have hmem : π ((u')⁻¹ * g') ∈ H := QuotientGroup.eq.mp heq
  rw [map_mul, map_inv] at hmem
  exact (QuotientGroup.eq.mpr hmem) ▸ hu'
/-- Pullback along `π : G' →* G` with `π c' = c` preserves `IsCMCosetType`. -/
theorem isCMCosetType_inflated {G' G : Type*} [Group G'] [Fintype G'] [Group G] [Fintype G] {π : G'
    →* G} {c' : G'} (hc' : IsCentralInvolution c') {c : G} (hπc : π c' = c) {H : Subgroup G}
    [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) : IsCMCosetType c'
    (inflatedSubgroup π H) (inflatedCosetType π H Φ) := by
  classical
  refine isCMCosetType_of_cosetLift_compl ⟨hc', fun h => hΦ.1.2 (hπc ▸ h)⟩ fun g' => ?_
  simp only [cosetLift_inflatedCosetType, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
    hπc]
  exact hΦ.mul_left_mem_cosetLift_iff (π g')
/-- Normalized expectation along a surjective homomorphism of finite groups. -/
theorem avg_comp_surjective {G' G : Type*} [Group G'] [Fintype G'] [Group G] [Fintype G] {𝕜 :
    Type*} [DivisionRing 𝕜] [CharZero 𝕜] {π : G' →* G} (hπ : Function.Surjective π) (f : G → 𝕜) :
    (Fintype.card G' : 𝕜)⁻¹ * (∑ g' : G', f (π g')) = (Fintype.card G : 𝕜)⁻¹ * ∑ g : G, f g := by
  classical
  have hcardK : ∀ g : G, (Finset.univ.filter (fun g' : G' => π g' = g)).card = (Finset.univ.filter
      (fun g' : G' => π g' = 1)).card := fun g => by
    obtain ⟨x₀, hx₀⟩ := hπ g
    refine Finset.card_bij (fun g' _ => x₀⁻¹ * g') ?_ (fun _ _ _ _ => mul_left_cancel) ?_
    · intro g' hg'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
      rw [map_mul, map_inv, hx₀, hg', inv_mul_cancel]
    · intro k hk
      exact ⟨x₀ * k, by simp [map_mul, hx₀, (Finset.mem_filter.mp hk).2], inv_mul_cancel_left x₀ k⟩
  let m : ℕ := (Finset.univ.filter (fun g' : G' => π g' = 1)).card
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, by simp⟩).ne'
  have hsum : (∑ g' : G', f (π g')) = (m : 𝕜) * ∑ g : G, f g := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g' : G' => π g') (fun _ _ => Finset.mem_univ
      _)]
    have hfib : ∀ g : G, (∑ x ∈ Finset.univ.filter (fun g' : G' => π g' = g), f (π x)) = (m : 𝕜) *
        f g := fun g => by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
        hcardK g, nsmul_eq_mul]
    simp only [hfib, ← Finset.mul_sum]
  have hcard_eq : Fintype.card G' = m * Fintype.card G := by
    have h1 : (∑ _g' : G', (1 : ℕ)) = ∑ _g : G, m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g' : G' => π g') (fun _ _ => Finset.mem_univ
        _)]
      exact Finset.sum_congr rfl fun g _ => by simp [hcardK g, m]
    simpa [mul_comm] using h1
  rw [hsum, hcard_eq, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hm_ne]
/-- **Galois Closure Inflation Invariance** of `cmKernel` and `colmezPairing` along `π`. -/
theorem cmKernel_and_pairing_inflated {G' G : Type*} [Group G'] [Fintype G'] [DecidableEq G']
    [Group G] [Fintype G] [DecidableEq G] {π : G' →* G} (hπ : Function.Surjective π) (H : Subgroup
    G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (g' : G') (L : G → ℂ) : cmKernel
    (inflatedSubgroup π H) (inflatedCosetType π H Φ) g' = cmKernel H Φ (π g') ∧ colmezPairing
    (inflatedSubgroup π H) (inflatedCosetType π H Φ) (fun x' => L (π x')) = colmezPairing H Φ L :=
    by
  have hind : ∀ x' : G', centeredIndicator (cosetLift (inflatedSubgroup π H) (inflatedCosetType π H
      Φ)) x' = centeredIndicator (cosetLift H Φ) (π x') := fun x' => by simp [centeredIndicator]
  have hauto : ∀ u' : G', rightAutocorr (cosetLift (inflatedSubgroup π H) (inflatedCosetType π H
      Φ)) u' = rightAutocorr (cosetLift H Φ) (π u') := fun u' => by
    simp only [rightAutocorr, hind, map_mul]
    exact avg_comp_surjective hπ (fun x : G =>
      centeredIndicator (cosetLift H Φ) x * centeredIndicator (cosetLift H Φ) (x * π u'))
  have hker : ∀ y' : G',
      cmKernel (inflatedSubgroup π H) (inflatedCosetType π H Φ) y' = cmKernel H Φ (π y') :=
    fun y' => by
      simp only [cmKernel, colmezKernel, hauto, map_mul, map_inv]
      exact avg_comp_surjective hπ (fun z : G => rightAutocorr (cosetLift H Φ) (z * π y' * z⁻¹))
  refine ⟨hker g', ?_⟩
  simp only [colmezPairing, hker]
  exact avg_comp_surjective hπ (fun g : G => (cmKernel H Φ g : ℂ) * L g)
/-! ### 5. Even-Character Annihilation and Unitary Representation Spectral Positivity -/
/-- Normalized Hermitian inner product `|G|⁻¹ * ∑ g : G, f g * conj (χ g)` on `G → ℂ`. -/
noncomputable def classInnerProduct {G : Type*} [Fintype G] (f χ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * starRingEnd ℂ (χ g)
/-- Colmez spectral multiplicity coefficient `⟨K_Φ, χ⟩_G` of `χ : G → ℂ`. -/
noncomputable def spectralCoeff {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (χ : G → ℂ) : ℂ :=
  classInnerProduct (fun g => (cmKernel H Φ g : ℂ)) χ
/-- Even-character annihilation and conjugate-inversion reality of `spectralCoeff H Φ χ`. -/
theorem spectralCoeff_even_zero_and_im_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c :
    G} {H : Subgroup G} [DecidablePred (· ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) {χ₁
    χ₂ : G → ℂ} (hEven : IsEvenFunction c χ₁) (hχ₂ : ∀ g : G, χ₂ g⁻¹ = starRingEnd ℂ (χ₂ g)) :
    spectralCoeff H Φ χ₁ = 0 ∧ (spectralCoeff H Φ χ₂).im = 0 := by
  refine ⟨?_, ?_⟩
  · have h1 : spectralCoeff H Φ χ₁ =
        colmezPairing H Φ (fun g => (0 : ℂ) + starRingEnd ℂ (χ₁ g)) := by
      simp [spectralCoeff, classInnerProduct, colmezPairing]
    rw [h1, colmezPairing_add_even hΦ (fun _ => 0) _ (fun g => congrArg (starRingEnd ℂ) (hEven g))]
    simp [colmezPairing]
  · apply Complex.conj_eq_iff_im.mp
    simp only [spectralCoeff, classInnerProduct, map_mul, map_inv₀, map_natCast, map_sum,
      Complex.conj_ofReal, starRingEnd_self_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    change (cmKernel H Φ g : ℂ) * χ₂ g = (cmKernel H Φ g⁻¹ : ℂ) * starRingEnd ℂ (χ₂ g⁻¹)
    simp only [cmKernel, (colmezKernel_class_one_inv _ g).2.2, hχ₂ g, starRingEnd_self_apply]
/-- Unitary matrix representation predicate `∀ g, ρ g⁻¹ = (ρ g)ᴴ` on `Matrix n n ℂ`. -/
def IsUnitaryMatrixRep {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →*
    Matrix n n ℂ) : Prop := ∀ g : G, ρ g⁻¹ = (ρ g).conjTranspose
/-- Operator-valued Fourier transform `M_S(ρ) = |G|⁻¹ • ∑ x : G, ψ_S(x) • ρ x`. -/
noncomputable def fourierMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] (S : Finset G) (ρ : G →* Matrix n n ℂ) : Matrix n n ℂ :=
    (Fintype.card G : ℂ)⁻¹ • ∑ x : G, (centeredIndicator S x : ℂ) • ρ x
/-- **Non-Abelian Unitary Representation Spectral Positivity** via Hilbert–Schmidt squared norm. -/
theorem spectralCoeff_unitaryMatrixRep_normSq_and_nonneg {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n] (H : Subgroup G) [DecidablePred (· ∈
    H)] (Φ : Finset (G ⧸ H)) (ρ : G →* Matrix n n ℂ) (hρ : IsUnitaryMatrixRep ρ) : spectralCoeff H
    Φ (fun g => Matrix.trace (ρ g)) = ∑ i : n, ∑ j : n, (Complex.normSq (fourierMatrix (cosetLift H
    Φ) ρ i j) : ℂ) ∧ 0 ≤ (spectralCoeff H Φ (fun g => Matrix.trace (ρ g))).re := by
  let S := cosetLift H Φ
  let M := fourierMatrix S ρ
  have hcl : IsClassFunction (fun g : G => starRingEnd ℂ (Matrix.trace (ρ g))) := fun z g => by
    dsimp only
    congr 1
    rw [map_mul, map_mul, Matrix.trace_mul_comm (ρ z * ρ g) (ρ z⁻¹), ← Matrix.mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have heq : spectralCoeff H Φ (fun g => Matrix.trace (ρ g)) = ∑ i : n, ∑ j : n, (Complex.normSq (M
      i j) : ℂ) := by
    change colmezPairing H Φ (fun g => starRingEnd ℂ (Matrix.trace (ρ g))) = _
    rw [colmezPairing_eq_rightAutocorr_pairing H Φ hcl]
    simp only [rightAutocorr, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hconj_tr : ∀ u : G, starRingEnd ℂ (ρ u).trace = (ρ u).conjTranspose.trace := fun _ => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, map_sum]
      rfl
    have hinner : ∀ x : G, (∑ g : G, (centeredIndicator S x : ℂ) * ((centeredIndicator S (x * g) :
        ℂ) * starRingEnd ℂ (ρ g).trace)) = ∑ y : G, Matrix.trace (((centeredIndicator S y : ℂ) • (ρ
        y).conjTranspose) * ((centeredIndicator S x : ℂ) • ρ x)) := fun x =>
      Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => by
        change (centeredIndicator S x : ℂ) * ((centeredIndicator S (x * g) : ℂ) * starRingEnd ℂ (ρ
          g).trace) = Matrix.trace (((centeredIndicator S (x * g) : ℂ) • (ρ (x * g)).conjTranspose)
          * ((centeredIndicator S x : ℂ) • ρ x))
        rw [hconj_tr g, ← hρ g, ← hρ (x * g)]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← map_mul,
          mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    simp only [S] at hinner
    simp only [hinner]
    have hMc : M.conjTranspose =
        (Fintype.card G : ℂ)⁻¹ • ∑ y : G, (centeredIndicator S y : ℂ) • (ρ y).conjTranspose :=
      Matrix.ext fun k i => by
        simp only [M, fourierMatrix, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul, star_mul', star_inv₀, star_natCast, star_sum,
          Complex.star_def, Complex.conj_ofReal]
    have hMdef : M = (Fintype.card G : ℂ)⁻¹ • ∑ x : G, (centeredIndicator S x : ℂ) • ρ x := rfl
    have hmat_prod : M.conjTranspose * M = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) • ∑ x
        : G, ∑ y : G, ((centeredIndicator S y : ℂ) • (ρ y).conjTranspose) * ((centeredIndicator S x
        : ℂ) • ρ x) := by
      rw [hMc, hMdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    have htr_prod : Matrix.trace (M.conjTranspose * M) = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G
        : ℂ)⁻¹ * ∑ x : G, ∑ y : G, Matrix.trace (((centeredIndicator S y : ℂ) • (ρ
        y).conjTranspose) * ((centeredIndicator S x : ℂ) • ρ x))) := by
      rw [hmat_prod, Matrix.trace_smul]
      simp only [Matrix.trace_sum, smul_eq_mul, mul_assoc]
    rw [← htr_prod]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  refine ⟨heq, ?_⟩
  rw [heq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
/-- Scalar 1D Parseval specialization `0 ≤ (spectralCoeff H Φ χ).re` for unitary `χ : G →* ℂ`. -/
theorem spectralCoeff_oneDim_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup
    G) [DecidablePred (· ∈ H)] (Φ : Finset (G ⧸ H)) (χ : G →* ℂ) (hχ : ∀ g : G, χ g⁻¹ = starRingEnd
    ℂ (χ g)) : 0 ≤ (spectralCoeff H Φ χ).re := by
  let ρ1 : G →* Matrix Unit Unit ℂ :=
    { toFun := fun g => Matrix.of fun _ _ => χ g
      map_one' := Matrix.ext fun _ _ => by simp
      map_mul' := fun _ _ => Matrix.ext fun _ _ => by simp [Matrix.mul_apply] }
  have hρ1 : IsUnitaryMatrixRep ρ1 := fun g =>
    Matrix.ext fun _ _ => by simp [ρ1, Matrix.conjTranspose_apply, hχ g]
  have htr : (fun g : G => Matrix.trace (ρ1 g)) = χ := funext fun _ => by simp [ρ1, Matrix.trace]
  simpa [htr] using (spectralCoeff_unitaryMatrixRep_normSq_and_nonneg H Φ ρ1 hρ1).2
/-! ### 6. CM-Type $2^g$ Averaging and Mackey Induced Trivial Characters -/
/-- Finset of all CM coset types `Φ : Finset (G ⧸ H)` attached to `(G, c, H)`. -/
def allCMCosetTypes {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G) (H : Subgroup G)
    [DecidablePred (· ∈ H)] : Finset (Finset (G ⧸ H)) :=
  Finset.univ.filter (fun Φ : Finset (G ⧸ H) => IsCMCosetType c H Φ)
/-- Every CM subgroup `H` has even index `2 * g` (`g ≥ 1`) and `2 ^ g` CM coset types. -/
theorem exists_genus_and_card_allCMCosetTypes {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c
    : G} {H : Subgroup G} [DecidablePred (· ∈ H)] (hCM : IsCMSubgroup c H) : ∃ g : ℕ, 0 < g ∧
    Fintype.card (G ⧸ H) = 2 * g ∧ (allCMCosetTypes c H).card = 2 ^ g := by
  let e := Fintype.equivFin (G ⧸ H)
  let B : Finset (G ⧸ H) := Finset.univ.filter (fun q => e q < e (c • q))
  have hB_compl : ∀ q : G ⧸ H, c • q ∈ B ↔ q ∉ B := fun q => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hCM.1.inv_and_involutive.2.2 H]
    have hne : e (c • q) ≠ e q := e.injective.ne (hCM.smul_ne_self q)
    omega
  have hB : IsCMCosetType c H B := isCMCosetType_of_cosetLift_compl hCM fun g => by
    rw [mem_cosetLift_iff, mem_cosetLift_iff]
    exact hB_compl (g : G ⧸ H)
  refine ⟨B.card, hB.compl_card_and_conj.2.2.1, hB.compl_card_and_conj.2.1.symm, ?_⟩
  rw [← Finset.card_powerset B]
  refine Finset.card_bij (fun Φ _ => Φ ∩ B)
    (fun Φ _ => Finset.mem_powerset.mpr Finset.inter_subset_right) ?_ ?_
  · intro Φ₁ hΦ₁ Φ₂ hΦ₂ heq
    have hCM₁ : IsCMCosetType c H Φ₁ := (Finset.mem_filter.mp hΦ₁).2
    have hCM₂ : IsCMCosetType c H Φ₂ := (Finset.mem_filter.mp hΦ₂).2
    ext q
    by_cases hq : q ∈ B
    · simpa [hq] using congrArg (q ∈ ·) heq
    · have hiff : c • q ∈ Φ₁ ↔ c • q ∈ Φ₂ :=
        by simpa [(hB_compl q).mpr hq] using congrArg (c • q ∈ ·) heq
      rw [hCM₁.compl_card_and_conj.1, hCM₂.compl_card_and_conj.1] at hiff
      tauto
  · intro A hA
    have hAsub : A ⊆ B := Finset.mem_powerset.mp hA
    let Φ := A ∪ conjCosets c H (B \ A)
    have hΦ_B : ∀ q ∈ B, q ∈ Φ ↔ q ∈ A := fun q hq => by
      simp only [Φ, Finset.mem_union, mem_conjCosets_iff hCM.1, Finset.mem_sdiff]
      exact ⟨fun h => h.elim id fun h2 => absurd hq ((hB_compl q).mp h2.1), Or.inl⟩
    have hΦ_notB : ∀ q : G ⧸ H, q ∉ B → (q ∈ Φ ↔ c • q ∈ B \ A) := fun q hq => by
      simp [Φ, hCM.1, show q ∉ A from fun h => hq (hAsub h)]
    have hCMΦ : IsCMCosetType c H Φ := isCMCosetType_of_cosetLift_compl hCM fun g => by
      rw [mem_cosetLift_iff, mem_cosetLift_iff]
      let q : G ⧸ H := (g : G ⧸ H)
      change c • q ∈ Φ ↔ q ∉ Φ
      by_cases hq : q ∈ B
      · rw [hΦ_notB (c • q) (fun h => ((hB_compl q).mp h) hq), hCM.1.inv_and_involutive.2.2 H,
          Finset.mem_sdiff, hΦ_B q hq]
        exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      · rw [hΦ_B (c • q) ((hB_compl q).mpr hq), hΦ_notB q hq, Finset.mem_sdiff]
        have hcq : c • q ∈ B := (hB_compl q).mpr hq
        tauto
    exact ⟨Φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCMΦ⟩, Finset.ext fun q =>
      ⟨fun h => (hΦ_B q (Finset.mem_inter.mp h).2).mp (Finset.mem_inter.mp h).1,
        fun hqA => Finset.mem_inter.mpr ⟨(hΦ_B q (hAsub hqA)).mpr hqA, hAsub hqA⟩⟩⟩
/-- Exact `$2^g$` count `(allCMCosetTypes c H).card = 2 ^ g` when `card (G ⧸ H) = 2 * g`. -/
theorem card_allCMCosetTypes_eq_two_pow {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G}
    {H : Subgroup G} [DecidablePred (· ∈ H)] (hCM : IsCMSubgroup c H) {g : ℕ} (hg : Fintype.card (G
    ⧸ H) = 2 * g) : (allCMCosetTypes c H).card = 2 ^ g := by
  obtain ⟨g', _, hg'1, hg'2⟩ := exists_genus_and_card_allCMCosetTypes hCM
  exact (by omega : g' = g) ▸ hg'2
/-- Single-orbit flip involution swapping `q₀` and `c • q₀` inside `Φ`. -/
def flipOrbit {G : Type*} [Group G] [Fintype G] (c : G) (H : Subgroup G) [DecidablePred (· ∈ H)]
    (q₀ : G ⧸ H) (Φ : Finset (G ⧸ H)) : Finset (G ⧸ H) :=
  Finset.univ.filter (fun q => if q = q₀ ∨ q = c • q₀ then q ∉ Φ else q ∈ Φ)
/-- Membership characterization and involutivity of `flipOrbit c H q₀` on `allCMCosetTypes c H`. -/
theorem flipOrbit_spec {G : Type*} [Group G] [Fintype G] {c : G} {H : Subgroup G} [DecidablePred (·
    ∈ H)] {Φ : Finset (G ⧸ H)} (hΦ : IsCMCosetType c H Φ) (q₀ : G ⧸ H) : (∀ q : G ⧸ H, q ∈
    flipOrbit c H q₀ Φ ↔ (if q = q₀ ∨ q = c • q₀ then q ∉ Φ else q ∈ Φ)) ∧ IsCMCosetType c H
    (flipOrbit c H q₀ Φ) ∧ flipOrbit c H q₀ (flipOrbit c H q₀ Φ) = Φ := by
  have hc := hΦ.1.1
  have hmem : ∀ Ψ : Finset (G ⧸ H), ∀ q : G ⧸ H, q ∈ flipOrbit c H q₀ Ψ ↔ (if q = q₀ ∨ q = c • q₀
      then q ∉ Ψ else q ∈ Ψ) := fun _ _ => by
    simp [flipOrbit]
  have horb : ∀ q : G ⧸ H, (c • q = q₀ ∨ c • q = c • q₀) ↔ (q = q₀ ∨ q = c • q₀) := fun q => by
    refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · exact Or.inr (by simpa [hc.inv_and_involutive.2.2 H] using congrArg (c • ·) h1)
      · exact Or.inl (by simpa [hc.inv_and_involutive.2.2 H] using congrArg (c • ·) h2)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (hc.inv_and_involutive.2.2 H q₀)
  have hCMFlip : IsCMCosetType c H (flipOrbit c H q₀ Φ) :=
    isCMCosetType_of_cosetLift_compl hΦ.1 fun g => by
      rw [mem_cosetLift_iff, mem_cosetLift_iff]
      let q : G ⧸ H := (g : G ⧸ H)
      change c • q ∈ flipOrbit c H q₀ Φ ↔ q ∉ flipOrbit c H q₀ Φ
      rw [hmem, hmem]
      by_cases h : q = q₀ ∨ q = c • q₀
      · simp only [h, (horb q).mpr h, ↓reduceIte, not_not]
        exact (hΦ.compl_card_and_conj.1 q).not_left
      · simp only [h, show ¬(c • q = q₀ ∨ c • q = c • q₀) from fun h1 => h ((horb q).mp h1),
          ↓reduceIte]
        exact hΦ.compl_card_and_conj.1 q
  refine ⟨hmem Φ, hCMFlip, Finset.ext fun q => ?_⟩
  rw [hmem, hmem]
  by_cases h : q = q₀ ∨ q = c • q₀
  all_goals simp [h]
/-- **Off-Orbit Sign Cancellation** across all `2 ^ g` CM coset types. -/
theorem sum_psiPhi_mul_eq_zero_of_off_orbit {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c :
    G) (H : Subgroup G) [DecidablePred (· ∈ H)] {u v : G} (hne1 : (v : G ⧸ H) ≠ (u : G ⧸ H)) (hne2
    : (v : G ⧸ H) ≠ c • (u : G ⧸ H)) : (∑ Φ ∈ allCMCosetTypes c H, psiPhi H Φ u * psiPhi H Φ v) = 0
    := by
  let S := ∑ Φ ∈ allCMCosetTypes c H, psiPhi H Φ u * psiPhi H Φ v
  have hbij : S = ∑ Φ ∈ allCMCosetTypes c H, psiPhi H (flipOrbit c H (u : G ⧸ H) Φ) u * psiPhi H
      (flipOrbit c H (u : G ⧸ H) Φ) v := by
    refine Finset.sum_bij (fun Φ _ => flipOrbit c H (u : G ⧸ H) Φ)
      (fun Φ hΦ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (flipOrbit_spec (Finset.mem_filter.mp hΦ).2 _).2.1⟩) ?_ ?_ ?_
    · intro Φ₁ hΦ₁ Φ₂ hΦ₂ heq
      have h2 := congrArg (flipOrbit c H (u : G ⧸ H)) heq
      rwa [(flipOrbit_spec (Finset.mem_filter.mp hΦ₁).2 _).2.2, (flipOrbit_spec
        (Finset.mem_filter.mp hΦ₂).2 _).2.2] at h2
    · exact fun Φ hΦ => ⟨flipOrbit c H (u : G ⧸ H) Φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (flipOrbit_spec (Finset.mem_filter.mp hΦ).2 _).2.1⟩,
        (flipOrbit_spec (Finset.mem_filter.mp hΦ).2 _).2.2⟩
    · exact fun Φ hΦ => by rw [(flipOrbit_spec (Finset.mem_filter.mp hΦ).2 _).2.2]
  have hneg : (∑ Φ ∈ allCMCosetTypes c H, psiPhi H (flipOrbit c H (u : G ⧸ H) Φ) u * psiPhi H
      (flipOrbit c H (u : G ⧸ H) Φ) v) = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Φ hΦ => ?_
    have hCMΦ : IsCMCosetType c H Φ := (Finset.mem_filter.mp hΦ).2
    have hsame : psiPhi H (flipOrbit c H (u : G ⧸ H) Φ) u = -psiPhi H Φ u := by
      simp only [psiPhi, centeredIndicator, mem_cosetLift_iff, (flipOrbit_spec hCMΦ _).1, true_or,
        ↓reduceIte]
      by_cases hu : (u : G ⧸ H) ∈ Φ
      all_goals simp [hu]
    have hother : psiPhi H (flipOrbit c H (u : G ⧸ H) Φ) v = psiPhi H Φ v := by
      simp only [psiPhi, centeredIndicator, mem_cosetLift_iff, (flipOrbit_spec hCMΦ _).1,
        not_or.mpr ⟨hne1, hne2⟩, ↓reduceIte]
    rw [hsame, hother, neg_mul]
  linarith
/-- Subgroup `H⁺ = H ⊔ cH ≤ G` fixing the totally real subfield `E⁺ ⊂ E`. -/
def totallyRealSubgroup {G : Type*} [Group G] {c : G} (hc : IsCentralInvolution c) (H : Subgroup G)
    : Subgroup G :=
  ⟨⟨⟨{x : G | x ∈ H ∨ c * x ∈ H}, fun {a b} ha hb => by
      rcases ha with ha | hca
      · exact hb.elim (fun hb => Or.inl (H.mul_mem ha hb)) fun hcb =>
          Or.inr ((show c * (a * b) = a * (c * b) by rw [← mul_assoc, hc.2.2 a, mul_assoc]) ▸
            H.mul_mem ha hcb)
      · exact hb.elim (fun hb => Or.inr ((mul_assoc c a b).symm ▸ H.mul_mem hca hb)) fun hcb =>
          Or.inl ((show (c * a) * (c * b) = a * b by
            rw [hc.2.2 a, mul_assoc, ← mul_assoc c c b, hc.1, one_mul]) ▸ H.mul_mem hca hcb)⟩,
    Or.inl H.one_mem⟩,
    fun {a} ha => ha.elim (fun h => Or.inl (H.inv_mem h)) fun hca => Or.inr
      ((by rw [mul_inv_rev, hc.inv_and_involutive.1, hc.2.2 a⁻¹] : c * a⁻¹ = (c * a)⁻¹) ▸
        H.inv_mem hca)⟩
/-- Decidability of membership in `totallyRealSubgroup hc H`. -/
scoped instance instDecidablePredMemTotallyRealSubgroup {G : Type*} [Group G] {c : G} (hc :
    IsCentralInvolution c) (H : Subgroup G) [DecidablePred (· ∈ H)] : DecidablePred (· ∈
    totallyRealSubgroup hc H) :=
  fun x => inferInstanceAs (Decidable (x ∈ H ∨ c * x ∈ H))
/-- Cardinality of `totallyRealSubgroup` is `2 * Fintype.card H` for any CM subgroup `(c, H)`. -/
theorem card_totallyRealSubgroup {G : Type*} [Group G] [Fintype G] {c : G} {H : Subgroup G}
    [DecidablePred (· ∈ H)] (hCM : IsCMSubgroup c H) : Fintype.card (totallyRealSubgroup hCM.1 H) =
    2 * Fintype.card H := by
  classical
  let sH : Finset G := Finset.univ.filter (· ∈ H)
  let scH : Finset G := Finset.univ.filter (fun x : G => c * x ∈ H)
  have hdisj : Disjoint sH scH := Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
    hCM.2 (by simpa [mul_inv_cancel_right] using
      H.mul_mem (Finset.mem_filter.mp hx₂).2 (H.inv_mem (Finset.mem_filter.mp hx₁).2))
  have hcard_scH : scH.card = sH.card :=
    Finset.card_bij (fun x _ => c * x)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ => mul_left_cancel)
      (fun y hy => ⟨c * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hCM.1.inv_and_involutive.2.1] using (Finset.mem_filter.mp hy).2⟩,
        hCM.1.inv_and_involutive.2.1 y⟩)
  have hunion : Finset.univ.filter (· ∈ totallyRealSubgroup hCM.1 H) = sH ∪ scH :=
    Finset.ext fun _ => by simp [totallyRealSubgroup, sH, scH]
  rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj, hcard_scH, ←
    Fintype.card_subtype, two_mul]
/-- Frobenius induced trivial character `(Ind_K^G 1)(g) = |K|⁻¹ * #{z ∈ G | z * g * z⁻¹ ∈ K}`. -/
noncomputable def inducedTrivialChar {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    [DecidablePred (· ∈ K)] (g : G) : ℝ :=
  (Fintype.card K : ℝ)⁻¹ * ∑ z : G, if z * g * z⁻¹ ∈ K then 1 else 0
/-- **Averaged Colmez–Chowla–Selberg Kernel Theorem** (Andreatta–Goren–Howard–Madapusi Pera 2018):
averaging `cmKernel H Φ g` across all `2 ^ g` CM coset types yields `(2 * |G ⧸ H|)⁻¹ * (Ind_H^G
1(g) - Ind_{H⁺}^G 1(g))`. -/
theorem avg_cmKernel_eq_induced_diff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : G} {H :
    Subgroup G} [DecidablePred (· ∈ H)] (hCM : IsCMSubgroup c H) (g : G) : ((allCMCosetTypes c
    H).card : ℝ)⁻¹ * (∑ Φ ∈ allCMCosetTypes c H, cmKernel H Φ g) = (2 * (Fintype.card (G ⧸ H) :
    ℝ))⁻¹ * (inducedTrivialChar H g - inducedTrivialChar (totallyRealSubgroup hCM.1 H) g) := by
  have hc := hCM.1
  let N : ℝ := ((allCMCosetTypes c H).card : ℝ)
  have hN_ne : N ≠ 0 := by
    obtain ⟨g₀, _, _, hc0⟩ := exists_genus_and_card_allCMCosetTypes hCM
    have hpos : 0 < (allCMCosetTypes c H).card := by
      rw [hc0]
      positivity
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLag : (Fintype.card G : ℝ) = (Fintype.card (G ⧸ H) : ℝ) * (Fintype.card H : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup H)
  have hdisj_mem : ∀ w : G, ¬(w ∈ H ∧ c * w ∈ H) := fun w ⟨hw, hcw⟩ =>
    hCM.2 (by simpa [mul_inv_cancel_right] using H.mul_mem hcw (H.inv_mem hw))
  have hinv_id : ∀ u v : G, (u * v)⁻¹ * (c * u) = (c * v)⁻¹ := fun u v => by
    rw [mul_inv_rev, mul_assoc, hc.2.2 u, ← mul_assoc u⁻¹ u c, inv_mul_cancel, one_mul,
      mul_inv_rev, hc.inv_and_involutive.1]
  have hpair_avg : ∀ z x : G, N⁻¹ * (∑ Φ ∈ allCMCosetTypes c H, centeredIndicator (cosetLift H Φ) x
      * centeredIndicator (cosetLift H Φ) (x * (z * g * z⁻¹))) = (1 / 4 : ℝ) * ((if z * g * z⁻¹ ∈ H
      then (1 : ℝ) else 0) - (if c * (z * g * z⁻¹) ∈ H then (1 : ℝ) else 0)) := fun z x => by
    let w := z * g * z⁻¹
    by_cases hw1 : w ∈ H
    · have hw2 : c * w ∉ H := fun h => hdisj_mem w ⟨hw1, h⟩
      have hsame : ∀ Φ ∈ allCMCosetTypes c H, centeredIndicator (cosetLift H Φ) x *
          centeredIndicator (cosetLift H Φ) (x * w) = 1 / 4 := fun Φ _ => by
        have hcos : ((x * w : G) : G ⧸ H) = (x : G ⧸ H) :=
          QuotientGroup.eq.mpr (by simpa [mul_inv_rev, mul_assoc] using H.inv_mem hw1)
        have hind_eq : centeredIndicator (cosetLift H Φ) (x * w) = centeredIndicator (cosetLift H
            Φ) x := by
          simp only [centeredIndicator, mem_cosetLift_iff, hcos]
        rw [hind_eq, ← sq, (centeredIndicator_sq_and_invFinset _ x).1]
      rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
        hN_ne, one_mul]
      simp [w, hw1, hw2]
    · by_cases hw2 : c * w ∈ H
      · have hconj : ∀ Φ ∈ allCMCosetTypes c H,
            centeredIndicator (cosetLift H Φ) x *
              centeredIndicator (cosetLift H Φ) (x * w) = -(1 / 4) := fun Φ hΦ => by
          have hCMΦ : IsCMCosetType c H Φ := (Finset.mem_filter.mp hΦ).2
          have hcos : ((x * w : G) : G ⧸ H) = ((c * x : G) : G ⧸ H) :=
            QuotientGroup.eq.mpr ((hinv_id x w).symm ▸ H.inv_mem hw2)
          have hind_eq : centeredIndicator (cosetLift H Φ) (x * w) = psiPhi H Φ (c * x) := by
            simp only [psiPhi, centeredIndicator, mem_cosetLift_iff, hcos]
          rw [hind_eq, (psiPhi_odd_and_sum_zero hCMΦ).1 x, psiPhi, mul_neg, ← sq,
            (centeredIndicator_sq_and_invFinset _ x).1]
        rw [Finset.sum_congr rfl hconj, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_ne, one_mul]
        simp [w, hw1, hw2]
      · have hne1 : ((x * w : G) : G ⧸ H) ≠ (x : G ⧸ H) := fun heq =>
          hw1 (by simpa [inv_mul_cancel_left] using QuotientGroup.eq.mp heq.symm)
        have hne2 : ((x * w : G) : G ⧸ H) ≠ c • (x : G ⧸ H) := fun heq => hw2 (by
          have hm : (c * x)⁻¹ * (x * w) ∈ H := QuotientGroup.eq.mp heq.symm
          rwa [mul_inv_rev, mul_assoc, hc.inv_and_involutive.1, ← mul_assoc c x w, hc.2.2 x,
            mul_assoc, inv_mul_cancel_left] at hm)
        rw [show (∑ Φ ∈ allCMCosetTypes c H, centeredIndicator (cosetLift H Φ) x *
          centeredIndicator (cosetLift H Φ) (x * w)) = 0 from sum_psiPhi_mul_eq_zero_of_off_orbit c
          H hne1 hne2, mul_zero]
        simp [w, hw1, hw2]
  have lhs_eq : N⁻¹ * (∑ Φ ∈ allCMCosetTypes c H, cmKernel H Φ g) = (4 * (Fintype.card G : ℝ))⁻¹ *
      ∑ z : G, ((if z * g * z⁻¹ ∈ H then (1 : ℝ) else 0) - (if c * (z * g * z⁻¹) ∈ H then (1 : ℝ)
      else 0)) := by
    simp only [cmKernel, colmezKernel_eq_double_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_left_comm N⁻¹ (((Fintype.card G : ℝ) ^ 2)⁻¹)]
    have hz_sum : N⁻¹ * (∑ z : G, ∑ Φ ∈ allCMCosetTypes c H, ∑ x : G, centeredIndicator (cosetLift
        H Φ) x * centeredIndicator (cosetLift H Φ) (x * (z * g * z⁻¹))) = ∑ z : G, (Fintype.card G
        : ℝ) * ((1 / 4 : ℝ) * ((if z * g * z⁻¹ ∈ H then (1 : ℝ) else 0) - (if c * (z * g * z⁻¹) ∈ H
        then (1 : ℝ) else 0))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      simp only [hpair_avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hz_sum]
    simp only [← mul_assoc, ← Finset.mul_sum]
    congr 1
    field_simp [hG_ne]
  have rhs_eq : (2 * (Fintype.card (G ⧸ H) : ℝ))⁻¹ * (inducedTrivialChar H g - inducedTrivialChar
      (totallyRealSubgroup hc H) g) = (4 * (Fintype.card G : ℝ))⁻¹ * ∑ z : G, ((if z * g * z⁻¹ ∈ H
      then (1 : ℝ) else 0) - (if c * (z * g * z⁻¹) ∈ H then (1 : ℝ) else 0)) := by
    rw [inducedTrivialChar, inducedTrivialChar, card_totallyRealSubgroup hCM, Nat.cast_mul,
      Nat.cast_ofNat]
    have htot_ind : ∀ z : G, (if z * g * z⁻¹ ∈ totallyRealSubgroup hc H then (1 : ℝ) else 0) = (if
        z * g * z⁻¹ ∈ H then (1 : ℝ) else 0) + (if c * (z * g * z⁻¹) ∈ H then (1 : ℝ) else 0) :=
        fun z => by
      change (if z * g * z⁻¹ ∈ H ∨ c * (z * g * z⁻¹) ∈ H then (1 : ℝ) else 0) = _
      by_cases h1 : z * g * z⁻¹ ∈ H
      · simp [h1, show c * (z * g * z⁻¹) ∉ H from fun h => hdisj_mem _ ⟨h1, h⟩]
      · by_cases h2 : c * (z * g * z⁻¹) ∈ H
        all_goals simp [h1, h2]
    simp only [htot_ind, Finset.sum_add_distrib]
    have hQH_ne : (Fintype.card (G ⧸ H) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hLag]
    field_simp [hH_ne, hQH_ne]
    rw [Finset.sum_sub_distrib]
    ring
  exact lhs_eq.trans rhs_eq.symm
/-! ### 7. Non-Galois Dihedral CM Family in Genus `g ≥ 2`, Ground Realizations, and Sharpness -/
/-- Decomposition of a sum over `DihedralGroup n` into rotations `r i` and reflections `sr i`. -/
theorem sum_dihedralGroup {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (f : DihedralGroup n →
    M) : (∑ x : DihedralGroup n, f x) = (∑ i : ZMod n, f (DihedralGroup.r i)) + ∑ i : ZMod n, f
    (DihedralGroup.sr i) := by
  rw [Fintype.sum_equiv DihedralGroup.equivSum f (fun s => Sum.elim (fun i => f (DihedralGroup.r
    i)) (fun i => f (DihedralGroup.sr i)) s) (fun x => by cases x with | r _ => rfl | sr _ => rfl),
    Fintype.sum_sum_type]
  rfl
/-- Central involution `r g` in the non-abelian dihedral group `DihedralGroup (2 * g)`. -/
def dihedralCentralInv (g : ℕ) : DihedralGroup (2 * g) := DihedralGroup.r (g : ZMod (2 * g))
/-- `dihedralCentralInv g` is a central involution of `DihedralGroup (2 * g)` for every `g ≥ 1`. -/
theorem isCentralInvolution_dihedralCentralInv {g : ℕ} (hg : 1 ≤ g) : IsCentralInvolution
    (dihedralCentralInv g) := by
  have hNe : NeZero (2 * g) := ⟨by omega⟩
  have h2g : (g : ZMod (2 * g)) + (g : ZMod (2 * g)) = 0 := by
    simpa [two_mul] using (ZMod.natCast_self (2 * g) : ((2 * g : ℕ) : ZMod (2 * g)) = 0)
  have hneg : -(g : ZMod (2 * g)) = (g : ZMod (2 * g)) := neg_eq_iff_add_eq_zero.mpr h2g
  refine ⟨by simp [dihedralCentralInv, h2g], fun h => ?_, fun x => ?_⟩
  · have hr : DihedralGroup.r (g : ZMod (2 * g)) = DihedralGroup.r 0 := h
    injection hr with hmod
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rcases x with j | j
    · simp [dihedralCentralInv, add_comm]
    · simp [dihedralCentralInv, sub_eq_add_neg, hneg]
/-- Non-normal reflection subgroup `{r 0, sr 0}` of `DihedralGroup (2 * g)`. -/
def dihedralCMSubgroup (g : ℕ) : Subgroup (DihedralGroup (2 * g)) :=
  ⟨⟨⟨{x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.sr 0}, fun {a b} ha hb => by
      rcases ha with rfl | rfl
      all_goals
        rcases hb with rfl | rfl
        all_goals simp⟩, Or.inl rfl⟩,
    fun {a} ha => by
      rcases ha with rfl | rfl
      all_goals simp⟩
/-- Decidability of membership in `dihedralCMSubgroup g`. -/
scoped instance instDecidablePredMemDihedralCMSubgroup (g : ℕ) : DecidablePred (· ∈
    dihedralCMSubgroup g) :=
  fun x => inferInstanceAs (Decidable (x = DihedralGroup.r 0 ∨ x = DihedralGroup.sr 0))
/-- Canonical dihedral CM coset type `Φ_g = {[r 0], ..., [r (g - 1)]}` of genus `g`. -/
def dihedralCMCosetType (g : ℕ) : Finset (DihedralGroup (2 * g) ⧸ dihedralCMSubgroup g) :=
  (Finset.univ : Finset (Fin g)).image fun k =>
    ((DihedralGroup.r (k.1 : ZMod (2 * g)) : DihedralGroup (2 * g)) :
      DihedralGroup (2 * g) ⧸ dihedralCMSubgroup g)
/-- Rotation and reflection membership in `cosetLift` of `dihedralCMCosetType g`. -/
theorem mem_cosetLift_dihedral_r_and_sr (g : ℕ) [NeZero (2 * g)] (i : ZMod (2 * g)) :
    (DihedralGroup.r i ∈ cosetLift (dihedralCMSubgroup g) (dihedralCMCosetType g) ↔ i.val < g) ∧
    (DihedralGroup.sr i ∈ cosetLift (dihedralCMSubgroup g) (dihedralCMCosetType g) ↔ (-i).val < g)
    := by
  have hr_inj : ∀ a b : ZMod (2 * g), ((DihedralGroup.r a : DihedralGroup (2 * g)) : DihedralGroup
      (2 * g) ⧸ dihedralCMSubgroup g) = ((DihedralGroup.r b : DihedralGroup (2 * g)) :
      DihedralGroup (2 * g) ⧸ dihedralCMSubgroup g) ↔ a = b := fun a b =>
    ⟨fun h => (QuotientGroup.eq.mp h).elim (fun h1 => neg_add_eq_zero.mp (by injection h1))
        fun h2 => by injection h2, fun h => h ▸ rfl⟩
  have hr : ∀ u : ZMod (2 * g),
      DihedralGroup.r u ∈ cosetLift (dihedralCMSubgroup g) (dihedralCMCosetType g) ↔ u.val < g :=
    fun u => by
      simp only [mem_cosetLift_iff, dihedralCMCosetType, Finset.mem_image, Finset.mem_univ,
        true_and, hr_inj]
      refine ⟨?_, fun hu => ⟨⟨u.val, hu⟩, by simp⟩⟩
      rintro ⟨k, hk⟩
      rw [← hk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact k.2
  refine ⟨hr i, ?_⟩
  have hsr_eq : ((DihedralGroup.sr i : DihedralGroup (2 * g)) :
      DihedralGroup (2 * g) ⧸ dihedralCMSubgroup g) =
      ((DihedralGroup.r (-i) : DihedralGroup (2 * g)) : _) :=
    QuotientGroup.eq.mpr (Or.inr (by simp))
  rw [mem_cosetLift_iff, hsr_eq, ← mem_cosetLift_iff]
  exact hr (-i)
/-- `dihedralCMCosetType g` is a primitive CM coset type of genus `g` for every `g ≥ 1`. -/
theorem isPrimitiveCMCosetType_dihedral {g : ℕ} (hg : 1 ≤ g) [NeZero (2 * g)] :
    (dihedralCMCosetType g).card = g ∧ IsPrimitiveCMCosetType (dihedralCentralInv g)
    (dihedralCMSubgroup g) (dihedralCMCosetType g) := by
  have hc := isCentralInvolution_dihedralCentralInv hg
  have hCM : IsCMSubgroup (dihedralCentralInv g) (dihedralCMSubgroup g) :=
    ⟨hc, fun h => h.elim (fun h0 => hc.2.1 h0) (fun hs => by injection hs)⟩
  have hadd_half : ∀ u : ZMod (2 * g), ((g : ZMod (2 * g)) + u).val < g ↔ ¬u.val < g := fun u => by
    have hu_lt : u.val < 2 * g := u.val_lt
    by_cases hu : u.val < g
    · have h1 : (g : ZMod (2 * g)) + ((u.val : ℕ) : ZMod (2 * g)) =
          ((g + u.val : ℕ) : ZMod (2 * g)) := (Nat.cast_add g u.val).symm
      rw [ZMod.natCast_zmod_val] at h1
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (g : ZMod (2 * g)) + ((g + (u.val - g) : ℕ) : ZMod (2 * g)) =
          ((u.val - g : ℕ) : ZMod (2 * g)) := by
        rw [Nat.cast_add, ← add_assoc, show (g : ZMod (2 * g)) + g = 0 by simpa [two_mul] using
          (ZMod.natCast_self (2 * g) : ((2 * g : ℕ) : ZMod (2 * g)) = 0), zero_add]
      rw [show g + (u.val - g) = u.val by omega, ZMod.natCast_zmod_val] at h1
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have htype : IsCMCosetType (dihedralCentralInv g) (dihedralCMSubgroup g)
      (dihedralCMCosetType g) := isCMCosetType_of_cosetLift_compl hCM fun x => by
    rcases x with i | i
    · rw [dihedralCentralInv, DihedralGroup.r_mul_r, (mem_cosetLift_dihedral_r_and_sr g _).1,
        (mem_cosetLift_dihedral_r_and_sr g i).1]
      exact hadd_half i
    · rw [dihedralCentralInv, DihedralGroup.r_mul_sr, (mem_cosetLift_dihedral_r_and_sr g _).2,
        (mem_cosetLift_dihedral_r_and_sr g i).2, neg_sub, sub_eq_add_neg]
      exact hadd_half (-i)
  have hrk : ∀ k : ℕ, k < g → DihedralGroup.r (k : ZMod (2 * g)) ∈ cosetLift (dihedralCMSubgroup g)
      (dihedralCMCosetType g) := fun k hk => by
    rw [(mem_cosetLift_dihedral_r_and_sr g _).1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hk
  refine ⟨?_, htype, le_antisymm ?_ (subgroup_le_rightStabilizer_cosetLift _ _)⟩
  · unfold dihedralCMCosetType
    rw [Finset.card_image_of_injective _ fun a b hab => ?_, Finset.card_fin]
    have heq : (a.1 : ZMod (2 * g)) = (b.1 : ZMod (2 * g)) :=
      (QuotientGroup.eq.mp hab).elim (fun h1 => neg_add_eq_zero.mp (by injection h1)) fun h2 => by
        injection h2
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
      omega)] at hval
    exact Fin.ext hval
  · intro σ hσ
    rcases σ with m | m
    · by_cases hm0 : m = 0
      · exact hm0 ▸ Or.inl rfl
      · exfalso
        have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm0 ((ZMod.val_eq_zero m).mp h))
        have hm_lt : m.val < 2 * g := m.val_lt
        set k : ℕ := if m.val ≤ g then g - m.val else 0 with hk_def
        have hk_bounds : k < g ∧ g ≤ k + m.val ∧ k + m.val < 2 * g := by
          split_ifs at hk_def
          all_goals omega
        have hmul_in := (hσ _).mp (hrk k hk_bounds.1)
        have hsum : (k : ZMod (2 * g)) + m = ((k + m.val : ℕ) : ZMod (2 * g)) := by
          have h1 : (k : ZMod (2 * g)) + ((m.val : ℕ) : ZMod (2 * g)) =
              ((k + m.val : ℕ) : ZMod (2 * g)) := (Nat.cast_add k m.val).symm
          rwa [ZMod.natCast_zmod_val] at h1
        rw [DihedralGroup.r_mul_r, hsum, (mem_cosetLift_dihedral_r_and_sr g _).1, ZMod.val_natCast,
          Nat.mod_eq_of_lt hk_bounds.2.2] at hmul_in
        exact absurd hmul_in (not_lt.mpr hk_bounds.2.1)
    · by_cases hm0 : m = 0
      · exact hm0 ▸ Or.inr rfl
      · exfalso
        have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm0 ((ZMod.val_eq_zero m).mp h))
        have hm_lt : m.val < 2 * g := m.val_lt
        set k : ℕ := if m.val ≤ g then 0 else m.val - g with hk_def
        have hk_bounds : k < g ∧ k ≤ m.val ∧ 0 < m.val - k ∧ m.val - k ≤ g := by
          split_ifs at hk_def
          all_goals omega
        set d : ℕ := m.val - k
        have hmul_in := (hσ _).mp (hrk k hk_bounds.1)
        have hsub : m - (k : ZMod (2 * g)) = (d : ZMod (2 * g)) := by
          have h1 : ((d + k : ℕ) : ZMod (2 * g)) - (k : ZMod (2 * g)) = (d : ZMod (2 * g)) := by
            rw [Nat.cast_add, add_sub_cancel_right]
          rwa [show d + k = m.val by omega, ZMod.natCast_zmod_val] at h1
        have hd_val : ((d : ZMod (2 * g))).val = d := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hd_ne : (d : ZMod (2 * g)) ≠ 0 := fun h0 => by
          have hv := congrArg ZMod.val h0
          rw [hd_val, ZMod.val_zero] at hv
          omega
        rw [DihedralGroup.r_mul_sr, (mem_cosetLift_dihedral_r_and_sr g _).2, hsub] at hmul_in
        simp only [ZMod.neg_val, hd_ne, ↓reduceIte, hd_val] at hmul_in
        omega
/-- **Non-Self-Reflex Theorem in Arbitrary Genus `g ≥ 2`**. -/
theorem reflexSubgroup_dihedral_ne_self {g : ℕ} (hg : 2 ≤ g) [NeZero (2 * g)] : reflexSubgroup
    (dihedralCMSubgroup g) (dihedralCMCosetType g) ≠ dihedralCMSubgroup g := by
  intro heq
  have hsr_mem : DihedralGroup.sr 0 ∈ reflexSubgroup (dihedralCMSubgroup g) (dihedralCMCosetType g)
      := by
    rw [heq]
    exact Or.inr rfl
  have hv1 : ((1 : ℕ) : ZMod (2 * g)).val = 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hr1_in : DihedralGroup.r ((1 : ℕ) : ZMod (2 * g)) ∈ cosetLift (dihedralCMSubgroup g)
      (dihedralCMCosetType g) := by
    rw [(mem_cosetLift_dihedral_r_and_sr g _).1, hv1]
    omega
  have hmul_in := (hsr_mem _).mp hr1_in
  rw [DihedralGroup.sr_mul_r, zero_add, (mem_cosetLift_dihedral_r_and_sr g _).2] at hmul_in
  have h1_ne0 : ((1 : ℕ) : ZMod (2 * g)) ≠ 0 := fun h0 => by
    have hv := congrArg ZMod.val h0
    rw [hv1, ZMod.val_zero] at hv
    omega
  simp only [ZMod.neg_val, h1_ne0, ↓reduceIte, hv1] at hmul_in
  omega
/-- **Ground Realization 1 (`g = 2`, `D_4`)**: `dihedralCMCosetType 2` is primitive of genus `2`,
and `dihedralCMSubgroup 2` is not even conjugate to its reflex subgroup in `D_4`. -/
theorem quarticD4_primitive_and_reflex_not_conj : IsPrimitiveCMCosetType (dihedralCentralInv 2)
    (dihedralCMSubgroup 2) (dihedralCMCosetType 2) ∧ ∀ x : DihedralGroup 4, (dihedralCMSubgroup
    2).map (MulAut.conj x).toMonoidHom ≠ reflexSubgroup (dihedralCMSubgroup 2) (dihedralCMCosetType
    2) := by
  refine ⟨(isPrimitiveCMCosetType_dihedral (by omega)).2, fun x heq => ?_⟩
  have hsr3_mem : DihedralGroup.sr 3 ∈ reflexSubgroup (dihedralCMSubgroup 2) (dihedralCMCosetType
      2) := fun y => by
    rcases y with j | j
    · rw [DihedralGroup.sr_mul_r, (mem_cosetLift_dihedral_r_and_sr 2 j).1,
        (mem_cosetLift_dihedral_r_and_sr 2 (3 + j)).2]
      decide +revert
    · rw [DihedralGroup.sr_mul_sr, (mem_cosetLift_dihedral_r_and_sr 2 j).2,
        (mem_cosetLift_dihedral_r_and_sr 2 (j - 3)).1]
      decide +revert
  rw [← heq, Subgroup.mem_map] at hsr3_mem
  clear heq
  rcases hsr3_mem with ⟨u, hu, hconj⟩
  rcases hu with rfl | rfl
  · change x * DihedralGroup.r 0 * x⁻¹ = DihedralGroup.sr 3 at hconj
    simp only [DihedralGroup.r_zero, mul_one, mul_inv_cancel] at hconj
    injection hconj
  · change x * DihedralGroup.sr 0 * x⁻¹ = DihedralGroup.sr 3 at hconj
    rcases x with i | i
    · simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr.injEq] at hconj
      revert i hconj
      decide
    · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
        DihedralGroup.sr.injEq] at hconj
      revert i hconj
      decide
/-- Integer matrix entries of the faithful 2D unitary representation of `D_4`. -/
def d4RepEntry (x : DihedralGroup 4) (i j : Fin 2) : ℤ :=
  let sk : ℤ × ZMod 4 := match x with
    | DihedralGroup.r k => (1, k)
    | DihedralGroup.sr k => (if i = 0 then 1 else -1, k)
  sk.1 * if sk.2 = 0 then (if i = j then 1 else 0)
    else if sk.2 = 1 then (if i = j then 0 else if i = 0 then -1 else 1)
    else if sk.2 = 2 then (if i = j then -1 else 0)
    else (if i = j then 0 else if i = 0 then 1 else -1)
/-- Explicit 2D faithful unitary representation `ρ_2 : D_4 →* Matrix (Fin 2) (Fin 2) ℂ`. -/
def quarticD4UnitaryRep : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := Matrix.of fun i j => (d4RepEntry x i j : ℂ)
  map_one' := by
    have h1 : ∀ i j : Fin 2, d4RepEntry 1 i j = if i = j then 1 else 0 := by decide
    exact Matrix.ext fun i j => by simp [Matrix.one_apply, h1 i j]
  map_mul' x y := by
    have hmul : ∀ u v : DihedralGroup 4, ∀ i j : Fin 2, d4RepEntry (u * v) i j = d4RepEntry u i 0 *
        d4RepEntry v 0 j + d4RepEntry u i 1 * d4RepEntry v 1 j := by decide
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, hmul x y i j]
    push_cast
    ring
/-- `quarticD4UnitaryRep` is unitary and achieves strictly positive Colmez multiplicity `1 / 8`. -/
theorem quarticD4UnitaryRep_unitary_and_pos : IsUnitaryMatrixRep quarticD4UnitaryRep ∧
    spectralCoeff (dihedralCMSubgroup 2) (dihedralCMCosetType 2) (fun g => Matrix.trace
    (quarticD4UnitaryRep g)) = 1 / 8 := by
  have hunit : ∀ x : DihedralGroup 4, ∀ i j : Fin 2, d4RepEntry x⁻¹ i j = d4RepEntry x j i := by
    decide
  refine ⟨fun x => Matrix.ext fun i j =>
    by simp [quarticD4UnitaryRep, Matrix.conjTranspose_apply, hunit x i j], ?_⟩
  have htr_s : ∀ k : ZMod 4,
      d4RepEntry (DihedralGroup.sr k) 0 0 + d4RepEntry (DihedralGroup.sr k) 1 1 = 0 := by decide
  have hCM := quarticD4_primitive_and_reflex_not_conj.1.1
  rw [spectralCoeff, classInnerProduct, show Fintype.card (DihedralGroup 4) = 8 from
    DihedralGroup.card, sum_dihedralGroup]
  have hsum_s : (∑ i : ZMod 4, (cmKernel (dihedralCMSubgroup 2) (dihedralCMCosetType 2)
      (DihedralGroup.sr i) : ℂ) * starRingEnd ℂ (Matrix.trace (quarticD4UnitaryRep
        (DihedralGroup.sr i)))) = 0 := Finset.sum_eq_zero fun k _ => by
    have htk : Matrix.trace (quarticD4UnitaryRep (DihedralGroup.sr k)) = 0 := by
      simpa [quarticD4UnitaryRep, Matrix.trace, Fin.sum_univ_two] using
        congrArg (Int.cast (R := ℂ)) (htr_s k)
    simp [htk]
  have sum_zmod4 : ∀ f : ZMod 4 → ℂ, (∑ k : ZMod 4, f k) = f 0 + f 1 + f 2 + f 3 :=
    fun f => Fin.sum_univ_four f
  have htr_r : ∀ k : ZMod 4, Matrix.trace (quarticD4UnitaryRep (DihedralGroup.r k)) =
      ((d4RepEntry (DihedralGroup.r k) 0 0 + d4RepEntry (DihedralGroup.r k) 1 1 : ℤ) : ℂ) :=
    fun k => by simp [quarticD4UnitaryRep, Matrix.trace, Fin.sum_univ_two]
  have hr : d4RepEntry (DihedralGroup.r 0) 0 0 + d4RepEntry (DihedralGroup.r 0) 1 1 = 2 ∧
      d4RepEntry (DihedralGroup.r 1) 0 0 + d4RepEntry (DihedralGroup.r 1) 1 1 = 0 ∧
      d4RepEntry (DihedralGroup.r 2) 0 0 + d4RepEntry (DihedralGroup.r 2) 1 1 = -2 ∧
      d4RepEntry (DihedralGroup.r 3) 0 0 + d4RepEntry (DihedralGroup.r 3) 1 1 = 0 := by decide
  rw [hsum_s, add_zero, sum_zmod4, htr_r 0, htr_r 1, htr_r 2, htr_r 3, hr.1, hr.2.1,
    hr.2.2.1, hr.2.2.2, show DihedralGroup.r (0 : ZMod 4) = 1 by rfl,
    (cmKernel_one_odd_and_centralInv hCM).1,
    show DihedralGroup.r (2 : ZMod 4) = dihedralCentralInv 2 by rfl,
    (cmKernel_one_odd_and_centralInv hCM).2.2]
  simp only [Int.cast_zero, Int.cast_ofNat, Int.cast_neg, map_zero, map_ofNat, map_neg]
  norm_num
/-- **Ground Realization 2 (`g = 3`, `D_6`)**: `dihedralCMCosetType 3` is primitive of genus `3`
with `H* ≠ H` and non-zero off-center kernel value `1 / 12` at `r 1`. -/
theorem sexticD6_primitive_and_off_center : IsPrimitiveCMCosetType (dihedralCentralInv 3)
    (dihedralCMSubgroup 3) (dihedralCMCosetType 3) ∧ reflexSubgroup (dihedralCMSubgroup 3)
    (dihedralCMCosetType 3) ≠ dihedralCMSubgroup 3 ∧ cmKernel (dihedralCMSubgroup 3)
    (dihedralCMCosetType 3) (DihedralGroup.r 1) = 1 / 12 := by
  refine ⟨(isPrimitiveCMCosetType_dihedral (by omega)).2,
    reflexSubgroup_dihedral_ne_self (by omega), ?_⟩
  let S := cosetLift (dihedralCMSubgroup 3) (dihedralCMCosetType 3)
  have hauto1 : rightAutocorr S (DihedralGroup.r 1) = 1 / 12 := by
    rw [rightAutocorr_eq_sum_int, show Fintype.card (DihedralGroup 6) = 12 from DihedralGroup.card,
      sum_dihedralGroup]
    have hsum : (∑ i : ZMod 6, (if DihedralGroup.r i ∈ S then (1 : ℤ) else -1) * (if
        DihedralGroup.r i * DihedralGroup.r 1 ∈ S then 1 else -1)) + (∑ i : ZMod 6, (if
        DihedralGroup.sr i ∈ S then (1 : ℤ) else -1) * (if DihedralGroup.sr i * DihedralGroup.r 1 ∈
        S then 1 else -1)) = 4 := by
      simp only [S, DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, (mem_cosetLift_dihedral_r_and_sr
        3 _).1, (mem_cosetLift_dihedral_r_and_sr 3 _).2]
      decide
    rw [hsum]
    norm_num
  have hconj : ∀ z : DihedralGroup 6, rightAutocorr S (z * DihedralGroup.r 1 * z⁻¹) = 1 / 12 := by
    intro z
    rcases z with i | i
    · rw [show DihedralGroup.r i * DihedralGroup.r (1 : ZMod 6) * (DihedralGroup.r i)⁻¹ =
        DihedralGroup.r 1 by simp [add_comm], hauto1]
    · rw [show DihedralGroup.sr i * DihedralGroup.r (1 : ZMod 6) * (DihedralGroup.sr i)⁻¹ =
        (DihedralGroup.r 1)⁻¹ by simp, (rightAutocorr_one_and_inv S _).2, hauto1]
  have hcard12 : (Fintype.card (DihedralGroup 6) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [cmKernel, colmezKernel, S, hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←
    mul_assoc, inv_mul_cancel₀ hcard12, one_mul]
/-- Integer matrix entries of the 3D `c_3`-odd unitary representation of `D_6`. -/
def d6RepEntry (x : DihedralGroup 6) (i j : Fin 3) : ℤ :=
  match x with
  | DihedralGroup.r k => (if k.val % 2 = 0 then 1 else -1) *
      if (i.val : ZMod 3) = (j.val : ZMod 3) - (k.val : ZMod 3) then 1 else 0
  | DihedralGroup.sr k => (if k.val % 2 = 0 then 1 else -1) *
      if (i.val : ZMod 3) = (k.val : ZMod 3) - (j.val : ZMod 3) then 1 else 0
/-- Explicit 3D unitary representation `ρ_3 : D_6 →* Matrix (Fin 3) (Fin 3) ℂ`. -/
def sexticD6UnitaryRep : DihedralGroup 6 →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun x := Matrix.of fun i j => (d6RepEntry x i j : ℂ)
  map_one' := by
    have h1 : ∀ i j : Fin 3, d6RepEntry 1 i j = if i = j then 1 else 0 := by decide
    exact Matrix.ext fun i j => by simp [Matrix.one_apply, h1 i j]
  map_mul' x y := by
    have hmul : ∀ u v : DihedralGroup 6, ∀ i j : Fin 3, d6RepEntry (u * v) i j = d6RepEntry u i 0 *
        d6RepEntry v 0 j + d6RepEntry u i 1 * d6RepEntry v 1 j + d6RepEntry u i 2 *
        d6RepEntry v 2 j := by decide
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, hmul x y i j]
    push_cast
    ring
/-- **Sharpness 1 (Necessity of Conjugacy Projection)** on non-abelian `D_4` at `sr 0`. -/
theorem rightAutocorr_quarticD4_reflex_ne : rightAutocorr (reflexLift (dihedralCMSubgroup 2)
    (dihedralCMCosetType 2)) (DihedralGroup.sr 0) ≠ rightAutocorr (cosetLift (dihedralCMSubgroup 2)
    (dihedralCMCosetType 2)) (DihedralGroup.sr 0) := by
  let S := cosetLift (dihedralCMSubgroup 2) (dihedralCMCosetType 2)
  let R := reflexLift (dihedralCMSubgroup 2) (dihedralCMCosetType 2)
  rw [rightAutocorr_eq_sum_int, rightAutocorr_eq_sum_int, sum_dihedralGroup, sum_dihedralGroup]
  have hR : (∑ i : ZMod 4, (if DihedralGroup.r i ∈ R then (1 : ℤ) else -1) * (if DihedralGroup.r i
      * DihedralGroup.sr 0 ∈ R then 1 else -1)) + (∑ i : ZMod 4, (if DihedralGroup.sr i ∈ R then (1
      : ℤ) else -1) * (if DihedralGroup.sr i * DihedralGroup.sr 0 ∈ R then 1 else -1)) = 0 := by
    simp only [R, reflexLift, mem_invFinset_iff, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr,
      DihedralGroup.inv_r, DihedralGroup.inv_sr, (mem_cosetLift_dihedral_r_and_sr 2 _).1,
      (mem_cosetLift_dihedral_r_and_sr 2 _).2]
    decide
  have hS : (∑ i : ZMod 4, (if DihedralGroup.r i ∈ S then (1 : ℤ) else -1) * (if DihedralGroup.r i
      * DihedralGroup.sr 0 ∈ S then 1 else -1)) + (∑ i : ZMod 4, (if DihedralGroup.sr i ∈ S then (1
      : ℤ) else -1) * (if DihedralGroup.sr i * DihedralGroup.sr 0 ∈ S then 1 else -1)) = 8 := by
    simp only [S, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr, (mem_cosetLift_dihedral_r_and_sr
      2 _).1, (mem_cosetLift_dihedral_r_and_sr 2 _).2]
    decide
  rw [hR, hS, show Fintype.card (DihedralGroup 4) = 8 from DihedralGroup.card]
  norm_num
/-- **Sharpness 2 (Necessity of Half-Cardinality Partition)** on `D_4`. -/
theorem colmezKernel_empty_not_odd : ¬IsOddFunction (dihedralCentralInv 2) (colmezKernel (∅ :
    Finset (DihedralGroup 4))) := by
  intro hodd
  have hconst : ∀ g : DihedralGroup 4, colmezKernel (∅ : Finset (DihedralGroup 4)) g = 1 / 4 :=
    fun g => by
      have hcard : (Fintype.card (DihedralGroup 4) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [colmezKernel_eq_double_sum]
      simp only [centeredIndicator, Finset.notMem_empty, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
      ring
  have h1 := hodd 1
  rw [hconst, hconst] at h1
  norm_num at h1
/-- Explicit decidable trivial subgroup `{1}` of a group `G`. -/
def trivialSubgroup (G : Type*) [Group G] : Subgroup G :=
  ⟨⟨⟨{x | x = 1}, fun {a b} ha hb => by simp [show a = 1 from ha, show b = 1 from hb]⟩, rfl⟩,
    fun {a} ha => by simp [show a = 1 from ha]⟩
/-- Decidability of membership in `trivialSubgroup G`. -/
scoped instance instDecidablePredMemTrivialSubgroup (G : Type*) [Group G] [DecidableEq G] :
    DecidablePred (· ∈ trivialSubgroup G) := fun x => inferInstanceAs (Decidable (x = 1))
/-- Imprimitive CM coset type on `D_4` over `trivialSubgroup` from `dihedralCMCosetType 2`. -/
def imprimitiveD4CosetType : Finset (DihedralGroup 4 ⧸ trivialSubgroup (DihedralGroup 4)) :=
  (cosetLift (dihedralCMSubgroup 2) (dihedralCMCosetType 2)).image
    (fun g : DihedralGroup 4 => (g : DihedralGroup 4 ⧸ trivialSubgroup (DihedralGroup 4)))
/-- **Sharpness 3 (Necessity of Primitivity for Double-Reflex Equality)** on `D_4`. -/
theorem imprimitiveD4_cm_and_doubleReflex_ne : IsCMCosetType (dihedralCentralInv 2)
    (trivialSubgroup (DihedralGroup 4)) imprimitiveD4CosetType ∧ reflexSubgroup (reflexSubgroup
    (trivialSubgroup (DihedralGroup 4)) imprimitiveD4CosetType) (reflexCosetType (trivialSubgroup
    (DihedralGroup 4)) imprimitiveD4CosetType) ≠ trivialSubgroup (DihedralGroup 4) := by
  have hPrim := quarticD4_primitive_and_reflex_not_conj.1
  have hlift : cosetLift (trivialSubgroup (DihedralGroup 4)) imprimitiveD4CosetType = cosetLift
      (dihedralCMSubgroup 2) (dihedralCMCosetType 2) := by
    ext g
    simp only [mem_cosetLift_iff, imprimitiveD4CosetType, Finset.mem_image]
    refine ⟨?_, fun hg => ⟨g, hg, rfl⟩⟩
    rintro ⟨u, hu, heq⟩
    exact (inv_mul_eq_one.mp (QuotientGroup.eq.mp heq)) ▸ hu
  have hCM : IsCMCosetType (dihedralCentralInv 2) (trivialSubgroup (DihedralGroup 4))
      imprimitiveD4CosetType :=
    isCMCosetType_of_cosetLift_compl ⟨hPrim.1.1.1, fun h => hPrim.1.1.1.2.1 h⟩ fun g => by
      rw [hlift]
      exact hPrim.1.mul_left_mem_cosetLift_iff g
  refine ⟨hCM, fun heq => ?_⟩
  rw [(doubleReflexSubgroup_duality hCM).1, hlift, hPrim.2] at heq
  have hsr : DihedralGroup.sr 0 ∈ trivialSubgroup (DihedralGroup 4) := heq ▸ Or.inr rfl
  injection hsr
/-- Ground realization that `dihedralCentralInv 2` is a central involution of `D_4`. -/
theorem isCentralInvolution_quarticD4 : IsCentralInvolution (dihedralCentralInv 2) :=
  isCentralInvolution_dihedralCentralInv (by decide)
/-- Ground realization that `dihedralCentralInv 3` is a central involution of `D_6`. -/
theorem isCentralInvolution_sexticD6 : IsCentralInvolution (dihedralCentralInv 3) :=
  isCentralInvolution_dihedralCentralInv (by decide)
/-- Ground realization that `dihedralCMSubgroup 2` is a CM subgroup of `D_4`. -/
theorem isCMSubgroup_quarticD4 : IsCMSubgroup (dihedralCentralInv 2) (dihedralCMSubgroup 2) :=
  quarticD4_primitive_and_reflex_not_conj.1.1.1
/-- Ground realization that `dihedralCMSubgroup 3` is a CM subgroup of `D_6`. -/
theorem isCMSubgroup_sexticD6 : IsCMSubgroup (dihedralCentralInv 3) (dihedralCMSubgroup 3) :=
  sexticD6_primitive_and_off_center.1.1.1
/-- Ground realization that `dihedralCMCosetType 2` is a genus-`2` CM coset type on `D_4`. -/
theorem isCMCosetType_quarticD4 : IsCMCosetType (dihedralCentralInv 2) (dihedralCMSubgroup 2)
    (dihedralCMCosetType 2) := quarticD4_primitive_and_reflex_not_conj.1.1
/-- Ground realization that `dihedralCMCosetType 3` is a genus-`3` CM coset type on `D_6`. -/
theorem isCMCosetType_sexticD6 : IsCMCosetType (dihedralCentralInv 3) (dihedralCMSubgroup 3)
    (dihedralCMCosetType 3) := sexticD6_primitive_and_off_center.1.1
/-- Ground realization that `dihedralCMCosetType 2` is primitive on `D_4`. -/
theorem isPrimitiveCMCosetType_quarticD4 : IsPrimitiveCMCosetType (dihedralCentralInv 2)
    (dihedralCMSubgroup 2) (dihedralCMCosetType 2) := quarticD4_primitive_and_reflex_not_conj.1
/-- Ground realization that `dihedralCMCosetType 3` is primitive on `D_6`. -/
theorem isPrimitiveCMCosetType_sexticD6 : IsPrimitiveCMCosetType (dihedralCentralInv 3)
    (dihedralCMSubgroup 3) (dihedralCMCosetType 3) := sexticD6_primitive_and_off_center.1
/-- Ground realization that `quarticD4UnitaryRep` is a unitary 2D representation of `D_4`. -/
theorem isUnitaryMatrixRep_quarticD4UnitaryRep : IsUnitaryMatrixRep quarticD4UnitaryRep :=
  quarticD4UnitaryRep_unitary_and_pos.1
/-- Ground realization that `sexticD6UnitaryRep` is a unitary 3D representation of `D_6`. -/
theorem isUnitaryMatrixRep_sexticD6UnitaryRep : IsUnitaryMatrixRep sexticD6UnitaryRep := by
  have hunit : ∀ x : DihedralGroup 6, ∀ i j : Fin 3, d6RepEntry x⁻¹ i j = d6RepEntry x j i := by
    decide
  exact fun x => Matrix.ext fun i j =>
    by simp [sexticD6UnitaryRep, Matrix.conjTranspose_apply, hunit x i j]
private lemma isClassFunction_trace_hom {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℂ) : IsClassFunction (fun g => Matrix.trace (ρ g)) := fun z g => by
  dsimp only
  rw [map_mul, map_mul, Matrix.trace_mul_comm (ρ z * ρ g), ← Matrix.mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul]
/-- Character `g ↦ Tr(ρ_2(g))` of `quarticD4UnitaryRep` is a class function on `D_4`. -/
theorem isClassFunction_trace_quarticD4UnitaryRep :
    IsClassFunction (fun g : DihedralGroup 4 => Matrix.trace (quarticD4UnitaryRep g)) :=
  isClassFunction_trace_hom quarticD4UnitaryRep
/-- Character `g ↦ Tr(ρ_3(g))` of `sexticD6UnitaryRep` is a class function on `D_6`. -/
theorem isClassFunction_trace_sexticD6UnitaryRep :
    IsClassFunction (fun g : DihedralGroup 6 => Matrix.trace (sexticD6UnitaryRep g)) :=
  isClassFunction_trace_hom sexticD6UnitaryRep
/-- Ground realization that `cmKernel` on `(D_4, H_2, Φ_2)` is `c_2`-odd. -/
theorem isOddFunction_cmKernel_quarticD4 :
    IsOddFunction (dihedralCentralInv 2) (cmKernel (dihedralCMSubgroup 2) (dihedralCMCosetType 2))
    := (cmKernel_one_odd_and_centralInv isCMCosetType_quarticD4).2.1
/-- Ground realization that `cmKernel` on `(D_6, H_3, Φ_3)` is `c_3`-odd. -/
theorem isOddFunction_cmKernel_sexticD6 :
    IsOddFunction (dihedralCentralInv 3) (cmKernel (dihedralCMSubgroup 3) (dihedralCMCosetType 3))
    := (cmKernel_one_odd_and_centralInv isCMCosetType_sexticD6).2.1
private lemma isEvenFunction_comp_sq {G : Type*} [Group G] {α : Type*} {c : G}
    (hc : IsCentralInvolution c) (F : G → α) : IsEvenFunction c (fun g => F (g * g)) := fun g =>
  congrArg F (by
    rw [← mul_assoc (c * g) c g, mul_assoc c g c, ← hc.2.2 g, ← mul_assoc c c g, hc.1, one_mul])
/-- Squared-argument right autocorrelation is a `c_2`-even function on `D_4`. -/
theorem isEvenFunction_sq_rightAutocorr_quarticD4 : IsEvenFunction (dihedralCentralInv 2)
    (fun g : DihedralGroup 4 => rightAutocorr
      (cosetLift (dihedralCMSubgroup 2) (dihedralCMCosetType 2)) (g * g)) :=
  isEvenFunction_comp_sq isCentralInvolution_quarticD4 _
/-- Squared-argument right autocorrelation is a `c_3`-even function on `D_6`. -/
theorem isEvenFunction_sq_rightAutocorr_sexticD6 : IsEvenFunction (dihedralCentralInv 3)
    (fun g : DihedralGroup 6 => rightAutocorr
      (cosetLift (dihedralCMSubgroup 3) (dihedralCMCosetType 3)) (g * g)) :=
  isEvenFunction_comp_sq isCentralInvolution_sexticD6 _
end NumberTheory.Transcendental.ReflexLog
