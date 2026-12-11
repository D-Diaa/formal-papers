module

public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Fuzzy PSI via Oblivious Protocol Routing

Formalization of the oblivious-protocol-routing approach to fuzzy Private Set Intersection (PSI)
of Richardson, Rosulek, and Xu (ePrint 2024/1642), building on the spatial-hashing /
structure-aware PSI paradigm of Garimella, Rosulek, and Singh (CRYPTO 2022), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions & results

1. **Canonical dyadic interval cover**: `InBlock`, `BlockSub`, `IsCanonicalBlock`, `dyadicCover`
   (the maximal aligned dyadic blocks `(step, idx) ↦ [idx * 2^step, (idx + 1) * 2^step - 1]`
   inside `[lo, hi]`), `dyadicCover_partition` (exact disjoint partition with a unique covering
   block), and `card_dyadicCover_le_log` (`≤ 2 * (Nat.log 2 (hi - lo + 1) + 1)` blocks, also when
   `[lo, hi]` straddles a high-level boundary such as `[7, 8]`).
2. **Abstract oblivious protocol routing**: `ObliviousRouter` (a cover/probe family with
   `Near x y ↔ ∃ a ∈ Cover y, a ∈ Probe x` and `(Cover y ∩ Probe x).card ≤ 1`), its hit slot
   `ObliviousRouter.hitSlot`, the key-masked routing functionality `ObliviousRouter.route`
   (identified with the ideal batched OT answer in `ObliviousRouter.route_eq_batchOTAnswer`),
   `ObliviousRouter.map_route_uniform`, the product router `ObliviousRouter.pi` (multi-dimensional
   `L_∞` boxes), the binary prefix router `prefixRouter` (`w + 1` ancestor prefixes against
   `dyadicCover`), `prefixRouter_unique_hit`, `ballRouter`, and `ballRouter_card_cover_le`.
3. **Routed fuzzy PSI**: one unified execution distribution `routedFuzzyPSI` shared by
   `routedFuzzyPSI_correct` (no false negatives and false-positive probability
   `≤ nS * nR * |Probe| / |G|`), `routedFuzzyPSI_receiver_private` (the sender's routed view is
   exactly uniform, independent of the receiver set), and `routedFuzzyPSI_sender_private`
   (the receiver's joint view and output is simulated from the honest match pattern within
   `nS * nR * |Probe| / |G|`, hiding which dyadic node matched).
4. **Concrete non-vacuity witness**: `witness_rrx24_w4_delta3_G29`.

## Formalization notes

* Routing (the OPRF / key-masked batched-OT step) is modelled information-theoretically by its
  ideal functionality `ObliviousRouter.route`; each (sender item, receiver item) pair gets a fresh
  uniform routing key shared by all cover nodes of that receiver item, and fresh uniform masks.
* The sender returns, per pair, the *unordered* set of routed tags; the receiver's leakage is the
  honest match pattern `ObliviousRouter.matchPattern` (which pairs are near), never the matching
  dyadic node or level.
* The generic product router `ObliviousRouter.pi` uses `|ι|^d` probe slots; the paper's
  `O(d * log δ)` communication relies on additional spatial-hashing structure not formalized
  here, so all bounds are stated in terms of `Fintype.card ι = |Probe|`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.ObliviousRouting

/-! ### Section 1: Canonical dyadic interval cover -/

section Dyadic

/-- `x` lies in the aligned dyadic block `I = (step, idx)`, i.e. in
`[idx * 2^step, (idx + 1) * 2^step - 1]`. -/
def InBlock (x : ℕ) (I : ℕ × ℕ) : Prop := x / 2 ^ I.1 = I.2

instance (x : ℕ) (I : ℕ × ℕ) : Decidable (InBlock x I) :=
  inferInstanceAs (Decidable (x / 2 ^ I.1 = I.2))

/-- The aligned dyadic block `(s, idx)` is contained in the integer interval `[lo, hi]`. -/
def BlockSub (lo hi s idx : ℕ) : Prop := lo ≤ idx * 2 ^ s ∧ (idx + 1) * 2 ^ s ≤ hi + 1

instance (lo hi s idx : ℕ) : Decidable (BlockSub lo hi s idx) :=
  inferInstanceAs (Decidable (lo ≤ idx * 2 ^ s ∧ (idx + 1) * 2 ^ s ≤ hi + 1))

/-- A canonical block of `[lo, hi]`: contained in `[lo, hi]`, while its parent is not. -/
def IsCanonicalBlock (lo hi : ℕ) (I : ℕ × ℕ) : Prop :=
  BlockSub lo hi I.1 I.2 ∧ ¬ BlockSub lo hi (I.1 + 1) (I.2 / 2)

instance (lo hi : ℕ) (I : ℕ × ℕ) : Decidable (IsCanonicalBlock lo hi I) :=
  inferInstanceAs (Decidable (BlockSub lo hi I.1 I.2 ∧ ¬ BlockSub lo hi (I.1 + 1) (I.2 / 2)))

/-- Canonical dyadic decomposition of `[lo, hi]`: all maximal aligned dyadic blocks
`(step, idx)` contained in `[lo, hi]`. -/
def dyadicCover (lo hi : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.log 2 (hi - lo + 1) + 1)) ×ˢ (Finset.range (hi + 1))).filter
    (IsCanonicalBlock lo hi)

/-- Semantic form of `BlockSub`: every point of the block lies in `[lo, hi]`. -/
theorem blockSub_iff {lo hi s idx : ℕ} :
    BlockSub lo hi s idx ↔ ∀ y, y / 2 ^ s = idx → lo ≤ y ∧ y ≤ hi := by
  have hp : 0 < 2 ^ s := by positivity
  constructor
  · rintro ⟨h1, h2⟩ y rfl
    have a := Nat.div_mul_le_self y (2 ^ s)
    have b := Nat.lt_div_mul_add (a := y) hp
    have c := add_one_mul (y / 2 ^ s) (2 ^ s)
    constructor <;> omega
  · intro h
    have h1 := (h (idx * 2 ^ s) (Nat.mul_div_cancel idx hp)).1
    have c := add_one_mul idx (2 ^ s)
    have hd : ((idx + 1) * 2 ^ s - 1) / 2 ^ s = idx :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 := (h _ hd).2
    exact ⟨h1, by omega⟩

/-- Membership in `dyadicCover` is exactly canonicity. -/
theorem mem_dyadicCover {lo hi : ℕ} {I : ℕ × ℕ} :
    I ∈ dyadicCover lo hi ↔ IsCanonicalBlock lo hi I := by
  unfold dyadicCover
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := h
    have c := add_one_mul I.2 (2 ^ I.1)
    have hp : 2 ^ I.1 ≤ hi - lo + 1 := by omega
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hp)
  · obtain ⟨⟨h1, h2⟩, -⟩ := h
    have : I.2 + 1 ≤ (I.2 + 1) * 2 ^ I.1 := Nat.le_mul_of_pos_right _ (by positivity)
    omega

/-- Every block of `dyadicCover lo hi` has size at most `hi + 1 - lo`. -/
theorem pow_le_of_mem_dyadicCover {lo hi : ℕ} {I : ℕ × ℕ} (h : I ∈ dyadicCover lo hi) :
    2 ^ I.1 ≤ hi + 1 - lo := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_dyadicCover.1 h
  have c := add_one_mul I.2 (2 ^ I.1)
  omega

/-- Every point of a block of `dyadicCover lo hi` lies in `[lo, hi]`. -/
theorem mem_Icc_of_mem_dyadicCover {lo hi x : ℕ} {I : ℕ × ℕ} (h : I ∈ dyadicCover lo hi)
    (hx : InBlock x I) : lo ≤ x ∧ x ≤ hi :=
  blockSub_iff.1 (mem_dyadicCover.1 h).1 x hx

private theorem blockSub_mono {lo hi x s t : ℕ} (hst : s ≤ t)
    (h : BlockSub lo hi t (x / 2 ^ t)) : BlockSub lo hi s (x / 2 ^ s) := by
  rw [blockSub_iff] at h ⊢
  intro y hy
  apply h y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hy]

private theorem div_two_pow_div_two (x s : ℕ) : x / 2 ^ s / 2 = x / 2 ^ (s + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem exists_not_blockSub (lo hi x : ℕ) :
    ∃ s, ¬ BlockSub lo hi (s + 1) (x / 2 ^ (s + 1)) := by
  refine ⟨hi, fun ⟨_, h⟩ => ?_⟩
  have h1 : hi + 1 < 2 ^ (hi + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (hi + 1) ≤ (x / 2 ^ (hi + 1) + 1) * 2 ^ (hi + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  generalize 2 ^ (hi + 1) = P at h h1 h2
  omega

private theorem blockSub_of_lt_find {lo hi x : ℕ} (hx : lo ≤ x ∧ x ≤ hi) :
    ∀ s, (∀ t < s, BlockSub lo hi (t + 1) (x / 2 ^ (t + 1))) → BlockSub lo hi s (x / 2 ^ s)
  | 0, _ => by simp only [BlockSub, pow_zero, Nat.div_one, mul_one]; omega
  | t + 1, h => h t (Nat.lt_succ_self t)

/-- **Exact disjoint partition**: a point lies in `[lo, hi]` iff it lies in exactly one block of
`dyadicCover lo hi` (its unique canonical ancestor). -/
theorem dyadicCover_partition (lo hi x : ℕ) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃! I, I ∈ dyadicCover lo hi ∧ InBlock x I := by
  classical
  constructor
  · intro hx
    have hex := exists_not_blockSub lo hi x
    refine ⟨(Nat.find hex, x / 2 ^ Nat.find hex), ⟨mem_dyadicCover.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact blockSub_of_lt_find hx _ fun t ht => not_not.1 (Nat.find_min hex ht)
    · change ¬ BlockSub lo hi (Nat.find hex + 1) (x / 2 ^ Nat.find hex / 2)
      rw [div_two_pow_div_two]; exact Nat.find_spec hex
    · rintro ⟨s, idx⟩ ⟨hmem, hin⟩
      obtain ⟨h1, h2⟩ := mem_dyadicCover.1 hmem
      change x / 2 ^ s = idx at hin
      subst hin
      change ¬ BlockSub lo hi (s + 1) (x / 2 ^ s / 2) at h2
      rw [div_two_pow_div_two] at h2
      have hle : Nat.find hex ≤ s := Nat.find_min' hex h2
      have hge : s ≤ Nat.find hex := by
        by_contra hlt
        exact Nat.find_spec hex (blockSub_mono (by omega) h1)
      obtain rfl : s = Nat.find hex := le_antisymm hge hle
      rfl
  · rintro ⟨I, ⟨hmem, hin⟩, -⟩
    exact mem_Icc_of_mem_dyadicCover hmem hin

private theorem canonical_idx_cases {lo hi s a : ℕ} (h : IsCanonicalBlock lo hi (s, a)) :
    a = (lo + 2 ^ s - 1) / 2 ^ s ∨ a = (hi + 1) / 2 ^ s - 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [BlockSub] at h1 h2 h3
  have hp : 0 < 2 ^ s := by positivity
  rw [pow_succ] at h3
  generalize 2 ^ s = p at hp h1 h2 h3 ⊢
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' a
  · right
    have e0 : 2 * q / 2 = q := by omega
    have e1 : q * (p * 2) = 2 * (q * p) := by ring
    have e2 : (q + 1) * (p * 2) = 2 * (q * p) + 2 * p := by ring
    have e3 : 2 * q * p = 2 * (q * p) := by ring
    have e4 : (2 * q + 1) * p = 2 * (q * p) + p := by ring
    have e5 : (2 * q + 1 + 1) * p = 2 * (q * p) + 2 * p := by ring
    rw [e0, e1, e2] at h3
    rw [e3] at h1
    rw [e4] at h2
    have hd : (hi + 1) / p = 2 * q + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · left
    have e0 : (2 * q + 1) / 2 = q := by omega
    have e1 : q * (p * 2) = 2 * (q * p) := by ring
    have e2 : (q + 1) * (p * 2) = 2 * (q * p) + 2 * p := by ring
    have e4 : (2 * q + 1) * p = 2 * (q * p) + p := by ring
    have e5 : (2 * q + 1 + 1) * p = 2 * (q * p) + 2 * p := by ring
    rw [e0, e1, e2] at h3
    rw [e4] at h1
    rw [e5] at h2
    have hd : (lo + p - 1) / p = 2 * q + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

/-- **Logarithmic cover size**: `dyadicCover lo hi` has at most two blocks per level, hence at
most `2 * (Nat.log 2 (hi - lo + 1) + 1)` blocks. -/
theorem card_dyadicCover_le_log (lo hi : ℕ) :
    (dyadicCover lo hi).card ≤ 2 * (Nat.log 2 (hi - lo + 1) + 1) := by
  set L := Nat.log 2 (hi - lo + 1) + 1
  have hsub : dyadicCover lo hi ⊆ (Finset.range L).biUnion
      (fun s => {(s, (lo + 2 ^ s - 1) / 2 ^ s), (s, (hi + 1) / 2 ^ s - 1)}) := by
    rintro ⟨s, a⟩ hI
    have hr : s < L :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hI).1).1
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.2 hr, ?_⟩
    rcases canonical_idx_cases (mem_dyadicCover.1 hI) with h | h <;> simp [h]
  calc (dyadicCover lo hi).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.range L,
          ({(s, (lo + 2 ^ s - 1) / 2 ^ s), (s, (hi + 1) / 2 ^ s - 1)} : Finset (ℕ × ℕ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.range L, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * L := by simp [mul_comm]

/-- Straddling example: `[7, 8]` crosses the root boundary yet has only two blocks. -/
example : dyadicCover 7 8 = {(0, 7), (0, 8)} := by
  unfold dyadicCover
  rw [show Nat.log 2 (8 - 7 + 1) = 1 from
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  decide

end Dyadic

/-! ### Section 2: Abstract oblivious protocol routing and the prefix router -/

section Router

/-- **Oblivious protocol routing cover family**: a receiver item `y` publishes (obliviously) the
addresses `cover y`, a sender item `x` probes the addresses `probe x l` for slots `l : ι`, and at
most one probed address hits the cover. The routed closeness `ObliviousRouter.near` is
`Near x y ↔ ∃ a ∈ Cover y, a ∈ Probe x`. -/
structure ObliviousRouter (X Y Addr ι : Type*) [DecidableEq Addr] [Fintype ι] where
  /-- Receiver-side cover addresses of `y`. -/
  cover : Y → Finset Addr
  /-- Sender-side probe address of `x` at slot `l`. -/
  probe : X → ι → Addr
  /-- Distinct slots probe distinct addresses. -/
  probe_injective : ∀ x, Function.Injective (probe x)
  /-- `(Cover y ∩ Probe x).card ≤ 1`. -/
  card_inter_le_one : ∀ x y, (cover y ∩ Finset.univ.image (probe x)).card ≤ 1

namespace ObliviousRouter

variable {X Y Addr ι : Type*} [DecidableEq Addr] [Fintype ι]

/-- Build an `ObliviousRouter` from slot-level hit uniqueness. -/
def ofSlots (cover : Y → Finset Addr) (probe : X → ι → Addr)
    (hinj : ∀ x, Function.Injective (probe x))
    (huniq : ∀ x y l l', probe x l ∈ cover y → probe x l' ∈ cover y → l = l') :
    ObliviousRouter X Y Addr ι where
  cover := cover
  probe := probe
  probe_injective := hinj
  card_inter_le_one x y := Finset.card_le_one.2 fun a ha b hb => by
    obtain ⟨ha, hax⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb, hbx⟩ := Finset.mem_inter.1 hb
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hax
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hbx
    rw [huniq x y l l' ha hb]

variable (ρ : ObliviousRouter X Y Addr ι)

/-- The sender's probe set `Probe x`. -/
def probeSet (x : X) : Finset Addr := Finset.univ.image (ρ.probe x)

/-- Routed closeness: `Near x y ↔ ∃ a ∈ Cover y, a ∈ Probe x`. -/
def near (x : X) (y : Y) : Prop := ∃ a ∈ ρ.cover y, a ∈ ρ.probeSet x

theorem near_iff {x : X} {y : Y} : ρ.near x y ↔ ∃ a ∈ ρ.cover y, a ∈ ρ.probeSet x := Iff.rfl

/-- `|Probe x| = |ι|`. -/
theorem card_probeSet (x : X) : (ρ.probeSet x).card = Fintype.card ι :=
  (Finset.card_image_of_injective _ (ρ.probe_injective x)).trans Finset.card_univ

/-- Slot form of closeness. -/
theorem near_iff_exists_slot {x : X} {y : Y} : ρ.near x y ↔ ∃ l, ρ.probe x l ∈ ρ.cover y := by
  rw [ρ.near_iff, probeSet]
  exact ⟨fun ⟨a, ha, hx⟩ => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨l, ha⟩,
    fun ⟨l, hl⟩ => ⟨_, hl, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩⟩

/-- At most one slot hits the cover. -/
theorem hit_unique {x : X} {y : Y} {l l' : ι} (h : ρ.probe x l ∈ ρ.cover y)
    (h' : ρ.probe x l' ∈ ρ.cover y) : l = l' :=
  ρ.probe_injective x <| Finset.card_le_one.1 (ρ.card_inter_le_one x y) _
    (Finset.mem_inter.2 ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩) _
    (Finset.mem_inter.2 ⟨h', Finset.mem_image_of_mem _ (Finset.mem_univ l')⟩)

/-- The unique slot (if any) at which the probes of `x` hit the cover of `y`. -/
def hitSlot (x : X) (y : Y) : Option ι := by
  classical
  exact if h : ∃ l, ρ.probe x l ∈ ρ.cover y then some h.choose else none

/-- `hitSlot` returns exactly the slot whose probe hits the cover. -/
theorem hitSlot_eq_some_iff {x : X} {y : Y} {l : ι} :
    ρ.hitSlot x y = some l ↔ ρ.probe x l ∈ ρ.cover y := by
  unfold hitSlot
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun hl => ρ.hit_unique h.choose_spec hl⟩
  · exact ⟨fun e => by simp at e, fun hl => (h ⟨l, hl⟩).elim⟩

/-- `hitSlot` is empty exactly when `x` is not near `y`. -/
theorem hitSlot_eq_none_iff {x : X} {y : Y} : ρ.hitSlot x y = none ↔ ¬ ρ.near x y := by
  rw [near_iff_exists_slot, Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, hitSlot_eq_some_iff, not_exists]

variable [DecidableEq ι] {G : Type*}

/-- Key-masked slot routing: slot `l` returns the routing key `k` if `l` is the hit slot `o`, and
the mask `u l` otherwise. -/
def routeSlot (o : Option ι) (k : G) (u : ι → G) : ι → G := fun l => if o = some l then k else u l

/-- **Oblivious routing functionality**: the sender item `x` obtains, at each probe slot, the
receiver's routing key `k` for `y` exactly at the unique hit slot and an independent mask
elsewhere. -/
def route (x : X) (y : Y) (k : G) (u : ι → G) : ι → G := routeSlot (ρ.hitSlot x y) k u

/-- Unique hit: if `x` is near `y`, exactly one slot hits, and routing returns the key there and
the masks elsewhere. -/
theorem route_unique_hit {x : X} {y : Y} (h : ρ.near x y) :
    ∃! l, ρ.probe x l ∈ ρ.cover y ∧ ∀ (k : G) u, ρ.route x y k u = Function.update u l k := by
  obtain ⟨l, hl⟩ := ρ.near_iff_exists_slot.1 h
  refine ⟨l, ⟨hl, fun k u => funext fun l' => ?_⟩, fun l' hl' => ρ.hit_unique hl'.1 hl⟩
  simp only [route, routeSlot, ρ.hitSlot_eq_some_iff.2 hl, Option.some_inj,
    Function.update_apply, eq_comm]

/-- No hit: if `x` is not near `y`, every slot returns its mask. -/
theorem route_of_not_near {x : X} {y : Y} (h : ¬ ρ.near x y) (k : G) (u : ι → G) :
    ρ.route x y k u = u := by
  funext l; simp [route, routeSlot, ρ.hitSlot_eq_none_iff.2 h]

/-- Re-parametrization of the slot coins `(k, u)` exposing `routeSlot o k u` as first component. -/
def slotEquiv : Option ι → (G × (ι → G) ≃ (ι → G) × G)
  | none => Equiv.prodComm _ _
  | some l =>
    { toFun := fun p => (Function.update p.2 l p.1, p.2 l)
      invFun := fun q => (q.1 l, Function.update q.1 l q.2)
      left_inv := fun ⟨k, u⟩ => by simp
      right_inv := fun ⟨v, g⟩ => by simp }

omit [Fintype ι] in
/-- The first component of `slotEquiv o (k, u)` is the routed slot vector. -/
theorem slotEquiv_fst (o : Option ι) (p : G × (ι → G)) :
    (slotEquiv o p).1 = routeSlot o p.1 p.2 := by
  cases o with
  | none => funext l; simp [slotEquiv, routeSlot]
  | some l =>
    funext l'
    simp only [slotEquiv, Equiv.coe_fn_mk, routeSlot, Option.some_inj, Function.update_apply,
      eq_comm]

/-- Routed slots are exactly uniform: with a uniform key and uniform masks, every routing
pattern yields uniform answers. -/
theorem map_routeSlot_uniform [Fintype G] [Nonempty G] (o : Option ι) :
    (uniformOfFintype (G × (ι → G))).map (fun p => routeSlot o p.1 p.2) =
      uniformOfFintype (ι → G) := by
  have h : (fun p : G × (ι → G) => routeSlot o p.1 p.2) = Prod.fst ∘ slotEquiv o :=
    funext fun p => (slotEquiv_fst o p).symm
  rw [h, ← PMF.map_comp, uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

/-- Uniformity of the routing functionality for any sender/receiver pair. -/
theorem map_route_uniform [Fintype G] [Nonempty G] (x : X) (y : Y) :
    (uniformOfFintype (G × (ι → G))).map (fun p => ρ.route x y p.1 p.2) =
      uniformOfFintype (ι → G) :=
  map_routeSlot_uniform _

/-- The level-wise key-masked batched-OT query realizing `route`: the key holder offers
`(mask, key)` at each slot and the probe-membership bit selects. -/
def routingQuery {n : ℕ} {L : Type} (ρ : ObliviousRouter X Y Addr (Fin n)) (x : X) (y : Y)
    (k : L) (u : Fin n → L) :
    (s : Fin 2) → (Cslib.Crypto.Protocols.MPC.batchOTSpec n L).Query () s :=
  Fin.cases (motive := fun s => (Cslib.Crypto.Protocols.MPC.batchOTSpec n L).Query () s)
    (fun l b => if b then k else u l)
    (fun _ l => decide (ρ.probe x l ∈ ρ.cover y))

/-- `route` is the chooser's answer of the ideal batched OT on `routingQuery`. -/
theorem route_eq_batchOTAnswer {n : ℕ} {L : Type} (ρ : ObliviousRouter X Y Addr (Fin n))
    (x : X) (y : Y) (k : L) (u : Fin n → L) :
    ρ.route x y k u = Cslib.Crypto.Protocols.MPC.batchOTAnswer (routingQuery ρ x y k u) 1 := by
  funext l
  change routeSlot (ρ.hitSlot x y) k u l = if decide (ρ.probe x l ∈ ρ.cover y) then k else u l
  by_cases hl : ρ.probe x l ∈ ρ.cover y
  · simp [routeSlot, ρ.hitSlot_eq_some_iff.2 hl, hl]
  · have : ρ.hitSlot x y ≠ some l := fun e => hl (ρ.hitSlot_eq_some_iff.1 e)
    simp [routeSlot, this, hl]

/-- Pull back a router along a map of receiver items. -/
def comap {Y' : Type*} (f : Y' → Y) : ObliviousRouter X Y' Addr ι where
  cover y := ρ.cover (f y)
  probe := ρ.probe
  probe_injective := ρ.probe_injective
  card_inter_le_one x y := ρ.card_inter_le_one x (f y)

/-- **Multi-dimensional product router** (`L_∞` boxes): coordinatewise covers and probes. -/
def pi (d : ℕ) : ObliviousRouter (Fin d → X) (Fin d → Y) (Fin d → Addr) (Fin d → ι) :=
  ofSlots (fun y => Fintype.piFinset fun c => ρ.cover (y c))
    (fun x l c => ρ.probe (x c) (l c))
    (fun x _ _ h => funext fun c => ρ.probe_injective (x c) (congrFun h c))
    (fun _ _ _ _ h h' => funext fun c =>
      ρ.hit_unique (Fintype.mem_piFinset.1 h c) (Fintype.mem_piFinset.1 h' c))

omit [DecidableEq ι] in
/-- The product router routes exactly the coordinatewise-near (`L_∞`-box) pairs. -/
theorem pi_near_iff (d : ℕ) {x : Fin d → X} {y : Fin d → Y} :
    (ρ.pi d).near x y ↔ ∀ c, ρ.near (x c) (y c) := by
  rw [near_iff_exists_slot]
  simp only [ρ.near_iff_exists_slot]
  change (∃ l : Fin d → ι, (fun c => ρ.probe (x c) (l c)) ∈
    Fintype.piFinset fun c => ρ.cover (y c)) ↔ _
  simp only [Fintype.mem_piFinset]
  exact (Classical.skolem (p := fun c l => ρ.probe (x c) l ∈ ρ.cover (y c))).symm

end ObliviousRouter

/-- The `w + 1` binary ancestor prefixes `(level, x / 2^level)` of `x`. -/
def prefixProbe (w x : ℕ) (l : Fin (w + 1)) : ℕ × ℕ := ((l : ℕ), x / 2 ^ (l : ℕ))

private theorem prefix_near_iff (w : ℕ) (x : Fin (2 ^ w)) (I : ℕ × ℕ) :
    (I.1 ≤ x ∧ (x : ℕ) ≤ I.2) ↔
      ∃ l, prefixProbe w x l ∈ dyadicCover I.1 (min I.2 (2 ^ w - 1)) := by
  have hx := x.isLt
  have hiff : (I.1 ≤ x ∧ (x : ℕ) ≤ I.2) ↔ (I.1 ≤ x ∧ (x : ℕ) ≤ min I.2 (2 ^ w - 1)) := by
    omega
  rw [hiff]
  constructor
  · intro h
    obtain ⟨J, ⟨hJ, hin⟩, -⟩ := (dyadicCover_partition _ _ _).1 h
    have hp := pow_le_of_mem_dyadicCover hJ
    have hw : J.1 ≤ w := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
    refine ⟨⟨J.1, by omega⟩, ?_⟩
    have : prefixProbe w x ⟨J.1, by omega⟩ = J := Prod.ext rfl hin
    rw [this]; exact hJ
  · rintro ⟨l, hl⟩
    exact mem_Icc_of_mem_dyadicCover hl rfl

private theorem prefix_hit_unique (w : ℕ) (x : Fin (2 ^ w)) (I : ℕ × ℕ) (l l' : Fin (w + 1))
    (h : prefixProbe w x l ∈ dyadicCover I.1 (min I.2 (2 ^ w - 1)))
    (h' : prefixProbe w x l' ∈ dyadicCover I.1 (min I.2 (2 ^ w - 1))) : l = l' := by
  have hx := mem_Icc_of_mem_dyadicCover h rfl
  have := ((dyadicCover_partition _ _ _).1 hx).unique ⟨h, rfl⟩ ⟨h', rfl⟩
  exact Fin.ext (congrArg Prod.fst this)

/-- **Binary prefix router** on `Fin (2^w)`: receiver intervals `[lo, hi]` publish their
canonical dyadic cover (clipped to the domain), sender points probe their `w + 1` ancestor
prefixes. -/
def prefixRouter (w : ℕ) : ObliviousRouter (Fin (2 ^ w)) (ℕ × ℕ) (ℕ × ℕ) (Fin (w + 1)) :=
  ObliviousRouter.ofSlots (fun I => dyadicCover I.1 (min I.2 (2 ^ w - 1)))
    (fun x => prefixProbe w x) (fun _ _ _ h => Fin.ext (congrArg Prod.fst h))
    (prefix_hit_unique w)

/-- The prefix router routes exactly interval membership `x ∈ [lo, hi]`. -/
theorem prefixRouter_near_iff {w : ℕ} {x : Fin (2 ^ w)} {I : ℕ × ℕ} :
    (prefixRouter w).near x I ↔ I.1 ≤ x ∧ (x : ℕ) ≤ I.2 :=
  (prefixRouter w).near_iff_exists_slot.trans (prefix_near_iff w x I).symm

/-- **Prefix-router unique hit**: if `x ∈ [lo, hi]`, exactly one of the `w + 1` levels hits and
returns the routing key while the other `w` levels return their masks; otherwise all `w + 1`
levels return their masks. -/
theorem prefixRouter_unique_hit {G : Type*} (w lo hi : ℕ) (x : Fin (2 ^ w)) :
    ((lo ≤ x ∧ (x : ℕ) ≤ hi) → ∃! l, prefixProbe w x l ∈ (prefixRouter w).cover (lo, hi) ∧
        ∀ (k : G) u, (prefixRouter w).route x (lo, hi) k u = Function.update u l k) ∧
      (¬ (lo ≤ x ∧ (x : ℕ) ≤ hi) → ∀ (k : G) u, (prefixRouter w).route x (lo, hi) k u = u) :=
  ⟨fun h => (prefixRouter w).route_unique_hit (prefixRouter_near_iff.2 h),
    fun h k u => (prefixRouter w).route_of_not_near (mt prefixRouter_near_iff.1 h) k u⟩

/-- **1D fuzzy ball router**: receiver centers `y` with radius `δ`, routed as the interval
`[y - δ, y + δ]` through `prefixRouter`. -/
def ballRouter (w δ : ℕ) : ObliviousRouter (Fin (2 ^ w)) ℕ (ℕ × ℕ) (Fin (w + 1)) :=
  (prefixRouter w).comap fun y => (y - δ, y + δ)

/-- `ballRouter w δ` routes exactly the pairs at distance at most `δ`. -/
theorem ballRouter_near_iff {w δ : ℕ} {x : Fin (2 ^ w)} {y : ℕ} :
    (ballRouter w δ).near x y ↔ (x : ℕ) ≤ y + δ ∧ y ≤ x + δ := by
  change (prefixRouter w).near x (y - δ, y + δ) ↔ _
  rw [prefixRouter_near_iff]
  omega

/-- **`O(log δ)` receiver cover**: each ball publishes at most `2 * (Nat.log 2 (2δ + 1) + 1)`
dyadic addresses. -/
theorem ballRouter_card_cover_le (w δ y : ℕ) :
    ((ballRouter w δ).cover y).card ≤ 2 * (Nat.log 2 (2 * δ + 1) + 1) := by
  change (dyadicCover (y - δ) (min (y + δ) (2 ^ w - 1))).card ≤ _
  refine (card_dyadicCover_le_log _ _).trans ?_
  have : min (y + δ) (2 ^ w - 1) - (y - δ) + 1 ≤ 2 * δ + 1 := by omega
  have := Nat.log_mono_right (b := 2) this
  omega

end Router

/-! ### Section 3: Routed fuzzy PSI -/

section Measure

private theorem toOuterMeasure_ne_top' {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <|
    ((p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)) ▸
      MeasureTheory.measure_mono (Set.subset_univ s)

private theorem toOuterMeasure_toReal_mono' {α : Type*} (p : PMF α) {s t : Set α}
    (h : s ⊆ t) : (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top' p t) (MeasureTheory.measure_mono h)

private theorem toOuterMeasure_toReal_biUnion_le' {α κ : Type*} (p : PMF α) (J : Finset κ)
    (B : κ → Set α) :
    (p.toOuterMeasure (⋃ k ∈ J, B k)).toReal ≤ ∑ k ∈ J, (p.toOuterMeasure (B k)).toReal := by
  rw [← ENNReal.toReal_sum fun k _ => toOuterMeasure_ne_top' p (B k)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => toOuterMeasure_ne_top' p (B k))
    (MeasureTheory.measure_biUnion_finset_le J B)

private theorem dist_map_le_toOuterMeasure_ne {Ω β : Type*} [Fintype β]
    (p : PMF Ω) (f g : Ω → β) :
    dist (p.map f) (p.map g) ≤ (p.toOuterMeasure {ω | f ω ≠ g ω}).toReal := by
  classical
  let S : Finset β := Finset.univ.filter fun b => ((p.map g) b).toReal < ((p.map f) b).toReal
  have hsum : ∀ r : PMF β, ∑ b ∈ S, (r b).toReal = (r.toOuterMeasure (S : Set β)).toReal :=
    fun r => by rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun b _ => r.apply_ne_top b]
  have hsub : f ⁻¹' (S : Set β) ⊆ g ⁻¹' (S : Set β) ∪ {ω | f ω ≠ g ω} := fun ω hω =>
    if hfg : f ω = g ω then Or.inl (by simpa [hfg] using hω) else Or.inr hfg
  have hle_enn := (MeasureTheory.measure_mono hsub).trans
    (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) _ _)
  have hne := toOuterMeasure_ne_top' p
  have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) hle_enn
  rw [ENNReal.toReal_add (hne _) (hne _)] at hle_real
  rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt, Finset.sum_sub_distrib, hsum, hsum,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  linarith

private theorem map_eval_uniform {κ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype T]
    [Nonempty T] (a : κ) :
    (uniformOfFintype (κ → T)).map (fun f => f a) = uniformOfFintype T := by
  let emb : Unit ↪ κ := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have h := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := T) emb
  have h1 := uniformOfFintype_map_equiv (Equiv.funUnique Unit T)
  rw [← h1, ← h, PMF.map_comp]; rfl

end Measure

section PSI

variable {X Y Addr ι G : Type*} [DecidableEq Addr] [Fintype ι] [DecidableEq ι]
  [Fintype G] [DecidableEq G] [Nonempty G] {nR nS : ℕ}

/-- Joint protocol coins: for each (sender item, receiver item) pair, the receiver's routing key
and one routing mask per probe slot. -/
abbrev Coins (nS nR : ℕ) (ι G : Type*) : Type _ := Fin nS → Fin nR → G × (ι → G)

/-- Full transcript of one routed fuzzy PSI execution. -/
structure Transcript (nS nR : ℕ) (ι G : Type*) where
  /-- Receiver's routing keys, one per (sender slot, receiver item) pair. -/
  keys : Fin nS → Fin nR → G
  /-- Sender's routed answers at every probe slot (the sender's view). -/
  answers : Fin nS → Fin nR → ι → G
  /-- Sender-to-receiver message: the unordered set of routed tags per pair. -/
  tags : Fin nS → Fin nR → Finset G
  /-- Receiver's output. -/
  output : Finset (Fin nS)

/-- Receiver's decision rule: output sender slot `i` iff some key appears among its tags. -/
def psiDecide (keys : Fin nS → Fin nR → G) (tags : Fin nS → Fin nR → Finset G) :
    Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j, keys i j ∈ tags i j

/-- Simulator slot: plant the key at a fixed slot iff the pair matches. -/
def simSlot [Nonempty ι] (b : Bool) (k : G) (v : ι → G) : ι → G :=
  ObliviousRouter.routeSlot (if b then some (Classical.arbitrary ι) else none) k v

/-- Simulated receiver view from the match pattern `M` alone (fresh keys, planted tags). -/
def simReceiverView [Nonempty ι] (M : Fin nS → Fin nR → Bool) :
    PMF ((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) :=
  (uniformOfFintype (Coins nS nR ι G)).map fun ω =>
    (fun i j => (ω i j).1, fun i j => Finset.univ.image (simSlot (M i j) (ω i j).1 (ω i j).2))

/-- Ideal receiver joint distribution: simulated view together with the ideal output `out`. -/
def idealReceiverJoint [Nonempty ι] (M : Fin nS → Fin nR → Bool) (out : Finset (Fin nS)) :
    PMF (((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) × Finset (Fin nS)) :=
  (simReceiverView (ι := ι) M).map fun v => (v, out)

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

/-- Deterministic transcript of the routed fuzzy PSI protocol on coins `ω`. -/
def transcript (R : Fin nR → Y) (S : Fin nS → X) (ω : Coins nS nR ι G) :
    Transcript nS nR ι G where
  keys i j := (ω i j).1
  answers i j := ρ.route (S i) (R j) (ω i j).1 (ω i j).2
  tags i j := Finset.univ.image (ρ.route (S i) (R j) (ω i j).1 (ω i j).2)
  output := psiDecide (fun i j => (ω i j).1)
    fun i j => Finset.univ.image (ρ.route (S i) (R j) (ω i j).1 (ω i j).2)

/-- **Unified execution distribution** of routed fuzzy PSI, shared by correctness and both
privacy statements. -/
def routedFuzzyPSI (R : Fin nR → Y) (S : Fin nS → X) : PMF (Transcript nS nR ι G) :=
  (uniformOfFintype (Coins nS nR ι G)).map (ρ.transcript R S)

/-- Ideal fuzzy intersection: sender slots near some receiver item. -/
def fuzzyInter (R : Fin nR → Y) (S : Fin nS → X) : Finset (Fin nS) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, ρ.near (S i) (R j)

/-- Honest match pattern (the leakage of the routed protocol). -/
def matchPattern (R : Fin nR → Y) (S : Fin nS → X) : Fin nS → Fin nR → Bool := by
  classical
  exact fun i j => decide (ρ.near (S i) (R j))

/-- Sender's view: all routed answers. -/
def senderView (R : Fin nR → Y) (S : Fin nS → X) : PMF (Fin nS → Fin nR → ι → G) :=
  (ρ.routedFuzzyPSI R S).map Transcript.answers

/-- Receiver's view: its keys and the sender's tag sets. -/
def receiverView (R : Fin nR → Y) (S : Fin nS → X) :
    PMF ((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) :=
  (ρ.routedFuzzyPSI R S).map fun t => (t.keys, t.tags)

/-- Receiver's real joint view and output. -/
def receiverJoint (R : Fin nR → Y) (S : Fin nS → X) :
    PMF (((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) × Finset (Fin nS)) :=
  (ρ.routedFuzzyPSI R S).map fun t => ((t.keys, t.tags), t.output)

omit [DecidableEq ι] in
/-- Membership in the ideal fuzzy intersection. -/
theorem mem_fuzzyInter {R : Fin nR → Y} {S : Fin nS → X} {i : Fin nS} :
    i ∈ ρ.fuzzyInter R S ↔ ∃ j, ρ.near (S i) (R j) := by
  unfold fuzzyInter; simp

omit [Fintype G] [Nonempty G] in
/-- No false negatives, on every execution. -/
theorem mem_output_of_mem_fuzzyInter (R : Fin nR → Y) (S : Fin nS → X) (ω : Coins nS nR ι G)
    {i : Fin nS} (hi : i ∈ ρ.fuzzyInter R S) : i ∈ (ρ.transcript R S ω).output := by
  obtain ⟨j, hj⟩ := ρ.mem_fuzzyInter.1 hi
  obtain ⟨l, ⟨-, hroute⟩, -⟩ := ρ.route_unique_hit (G := G) hj
  simp only [transcript, psiDecide, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [hroute]; simp⟩⟩

omit [Fintype G] [Nonempty G] in
private theorem output_ne_subset (R : Fin nR → Y) (S : Fin nS → X) :
    {ω : Coins nS nR ι G | (ρ.transcript R S ω).output ≠ ρ.fuzzyInter R S} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin nS × Fin nR × ι)),
        {ω | (ω t.1 t.2.1).2 t.2.2 = (ω t.1 t.2.1).1} := by
  intro ω hne
  have hsub : ρ.fuzzyInter R S ⊆ (ρ.transcript R S ω).output :=
    fun i hi => ρ.mem_output_of_mem_fuzzyInter R S ω hi
  obtain ⟨i, hio, hif⟩ :=
    Finset.not_subset.1 fun hcon => hne (Finset.Subset.antisymm hcon hsub)
  simp only [transcript, psiDecide, Finset.mem_filter, Finset.mem_univ, true_and] at hio
  obtain ⟨j, hj⟩ := hio
  have hnear : ¬ ρ.near (S i) (R j) := fun h => hif (ρ.mem_fuzzyInter.2 ⟨j, h⟩)
  rw [ρ.route_of_not_near hnear] at hj
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hj
  exact Set.mem_iUnion₂.2 ⟨(i, j, l), Finset.mem_univ _, hl⟩

end ObliviousRouter

omit [DecidableEq G] in
private theorem prob_slot_collision (i : Fin nS) (j : Fin nR) (l : ι) :
    ((uniformOfFintype (Coins nS nR ι G)).toOuterMeasure
      {ω | (ω i j).2 l = (ω i j).1}).toReal = 1 / Fintype.card G := by
  classical
  have hset : {ω : Coins nS nR ι G | (ω i j).2 l = (ω i j).1} =
      (fun ω => ω i j) ⁻¹' {p | p.2 l = p.1} := rfl
  have hmap : (uniformOfFintype (Coins nS nR ι G)).map (fun ω => ω i j) =
      uniformOfFintype (G × (ι → G)) := by
    rw [show (fun ω : Coins nS nR ι G => ω i j) = (fun f => f j) ∘ (fun ω => ω i) from rfl,
      ← PMF.map_comp, map_eval_uniform, map_eval_uniform]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Finset.univ.filter fun p : G × (ι → G) =>
      p ∈ {p : G × (ι → G) | p.2 l = p.1}).card = Fintype.card (ι → G) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij' (fun p => p.2) (fun u => (u l, u)) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro u _; simp
    · intro p hp
      have hp' : p.2 l = p.1 := by simpa using hp
      exact Prod.ext hp' rfl
    · intro u _; rfl
  rw [hcard, Fintype.card_prod]
  have h1 : (Fintype.card (ι → G) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  field_simp

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

/-- **Correctness of routed fuzzy PSI**: zero false negatives (`fuzzyInter ⊆ output` on every
execution) and false-positive probability at most `nS * nR * |Probe| / |G|`. -/
theorem routedFuzzyPSI_correct (R : Fin nR → Y) (S : Fin nS → X) :
    (∀ t ∈ (ρ.routedFuzzyPSI (G := G) R S).support, ρ.fuzzyInter R S ⊆ t.output) ∧
      ((ρ.routedFuzzyPSI (G := G) R S).toOuterMeasure
          {t | t.output ≠ ρ.fuzzyInter R S}).toReal ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  refine ⟨fun t ht i hi => ?_, ?_⟩
  · rw [routedFuzzyPSI, PMF.support_map] at ht
    obtain ⟨ω, -, rfl⟩ := ht
    exact ρ.mem_output_of_mem_fuzzyInter R S ω hi
  · rw [routedFuzzyPSI, PMF.toOuterMeasure_map_apply]
    refine (toOuterMeasure_toReal_mono' _ (ρ.output_ne_subset R S)).trans
      ((toOuterMeasure_toReal_biUnion_le' _ _ _).trans (le_of_eq ?_))
    simp only [prob_slot_collision, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The sender's routed view is exactly uniform, whatever the receiver's set. -/
theorem senderView_eq_uniform (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.senderView (G := G) R S = uniformOfFintype (Fin nS → Fin nR → ι → G) := by
  let E : Coins nS nR ι G ≃ (Fin nS → Fin nR → (ι → G) × G) :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => slotEquiv (ρ.hitSlot (S i) (R j))
  let F : (Fin nS → Fin nR → (ι → G) × G) ≃
      (Fin nS → Fin nR → ι → G) × (Fin nS → Fin nR → G) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have h : Transcript.answers ∘ ρ.transcript (G := G) R S = Prod.fst ∘ (E.trans F) := by
    funext ω i j
    exact (slotEquiv_fst _ (ω i j)).symm
  rw [senderView, routedFuzzyPSI, PMF.map_comp, h, ← PMF.map_comp, uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

/-- **Receiver privacy of routed fuzzy PSI**: the sender's view is identically distributed for
any two receiver sets (hence within `nS * nR * |Probe| / |G|`). -/
theorem routedFuzzyPSI_receiver_private (R₁ R₂ : Fin nR → Y) (S : Fin nS → X) :
    ρ.senderView (G := G) R₁ S = ρ.senderView R₂ S ∧
      dist (ρ.senderView (G := G) R₁ S) (ρ.senderView R₂ S) ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  have h : ρ.senderView (G := G) R₁ S = ρ.senderView R₂ S := by
    rw [senderView_eq_uniform, senderView_eq_uniform]
  exact ⟨h, by rw [h, dist_self]; positivity⟩

end ObliviousRouter

/-- Per-pair coin re-randomization: swap the hit slot with the simulator's fixed slot. -/
private def slotPerm [Nonempty ι] : Option ι → (G × (ι → G) ≃ G × (ι → G))
  | none => Equiv.refl _
  | some l => Equiv.prodCongr (Equiv.refl G)
      ((Equiv.swap l (Classical.arbitrary ι)).arrowCongr (Equiv.refl G))

omit [Fintype ι] [DecidableEq G] [Fintype G] [Nonempty G] in
private theorem slotPerm_fst [Nonempty ι] (o : Option ι) (p : G × (ι → G)) :
    (slotPerm o p).1 = p.1 := by
  cases o <;> rfl

omit [Fintype G] [Nonempty G] in
private theorem image_routeSlot_eq [Nonempty ι] (o : Option ι) (k : G) (u : ι → G) :
    Finset.univ.image (ObliviousRouter.routeSlot o k u) =
      Finset.univ.image (simSlot o.isSome k (slotPerm o (k, u)).2) := by
  cases o with
  | none => simp [simSlot, slotPerm]
  | some l =>
    set σ := Equiv.swap l (Classical.arbitrary ι) with hσ
    have hcomp : ObliviousRouter.routeSlot (some l) k u = simSlot true k (u ∘ σ) ∘ σ := by
      funext x
      by_cases hx : x = l
      · subst hx; simp [simSlot, ObliviousRouter.routeSlot, σ]
      · have hne : σ x ≠ Classical.arbitrary ι := by
          rw [Ne, hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]; exact hx
        simp [simSlot, ObliviousRouter.routeSlot, Ne.symm hx, Ne.symm hne, σ]
    rw [hcomp, ← Finset.image_image, Finset.image_univ_equiv]
    simp [slotPerm, σ]
    rfl

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

omit [DecidableEq ι] in
private theorem matchPattern_eq_isSome (R : Fin nR → Y) (S : Fin nS → X) (i : Fin nS)
    (j : Fin nR) : ρ.matchPattern R S i j = (ρ.hitSlot (S i) (R j)).isSome := by
  unfold matchPattern
  cases h : ρ.hitSlot (S i) (R j) with
  | none => simp [ρ.hitSlot_eq_none_iff.1 h]
  | some l => simp [ρ.near_iff_exists_slot.2 ⟨l, ρ.hitSlot_eq_some_iff.1 h⟩]

/-- The receiver's real view equals the simulation from the honest match pattern. -/
theorem receiverView_eq_sim [Nonempty ι] (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.receiverView (G := G) R S = simReceiverView (ι := ι) (G := G) (ρ.matchPattern R S) := by
  let P : Coins nS nR ι G ≃ Coins nS nR ι G :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => slotPerm (ρ.hitSlot (S i) (R j))
  let simF : Coins nS nR ι G → (Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G) :=
    fun ω => (fun i j => (ω i j).1,
      fun i j => Finset.univ.image (simSlot (ρ.matchPattern R S i j) (ω i j).1 (ω i j).2))
  have h : (fun t : Transcript nS nR ι G => (t.keys, t.tags)) ∘ ρ.transcript R S = simF ∘ P := by
    funext ω
    refine Prod.ext (funext fun i => funext fun j => (slotPerm_fst _ (ω i j)).symm)
      (funext fun i => funext fun j => ?_)
    change Finset.univ.image (routeSlot (ρ.hitSlot (S i) (R j)) (ω i j).1 (ω i j).2) =
      Finset.univ.image (simSlot (ρ.matchPattern R S i j) (slotPerm _ (ω i j)).1
        (slotPerm _ (ω i j)).2)
    rw [slotPerm_fst, matchPattern_eq_isSome]
    exact image_routeSlot_eq _ _ _
  rw [receiverView, routedFuzzyPSI, PMF.map_comp, h, ← PMF.map_comp,
    uniformOfFintype_map_equiv]
  rfl

/-- **Sender privacy of routed fuzzy PSI**: the receiver's view is exactly simulated from the
honest match pattern (hiding which dyadic node / probe slot matched), and its joint view and
output is within `nS * nR * |Probe| / |G|` of the simulated view paired with `fuzzyInter`. -/
theorem routedFuzzyPSI_sender_private [Nonempty ι] (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.receiverView (G := G) R S = simReceiverView (ι := ι) (G := G) (ρ.matchPattern R S) ∧
      dist (ρ.receiverJoint (G := G) R S)
          (idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S)) ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  refine ⟨ρ.receiverView_eq_sim R S, ?_⟩
  have hreal : ρ.receiverJoint (G := G) R S =
      (ρ.receiverView R S).map fun v => (v, psiDecide v.1 v.2) := by
    rw [receiverJoint, receiverView, routedFuzzyPSI, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  have hideal : idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S) =
      (ρ.receiverView R S).map fun v => (v, ρ.fuzzyInter R S) := by
    rw [idealReceiverJoint, ρ.receiverView_eq_sim]
  rw [hreal, hideal]
  refine (dist_map_le_toOuterMeasure_ne _ _ _).trans (le_trans (le_of_eq ?_)
    (ρ.routedFuzzyPSI_correct R S).2)
  rw [receiverView, routedFuzzyPSI, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, true_and]
  rfl

end ObliviousRouter

end PSI

/-! ### Section 4: Concrete non-vacuity witness -/

/-- **Non-vacuity witness** (`w = 4`, `y = 7`, `δ = 3`, `G = ZMod 29`): the interval `[4, 10]`
has canonical cover `{[10, 10], [8, 9], [4, 7]}` of size `3 ≤ 6`, the point `x = 6` hits exactly
at level `2`, the point `x = 12` hits nowhere, and the routed PSI false-positive bound is
`5 / 29 < 1`. -/
theorem witness_rrx24_w4_delta3_G29 :
    dyadicCover 4 10 = {(0, 10), (1, 4), (2, 1)} ∧ (dyadicCover 4 10).card = 3 ∧
      (dyadicCover 4 10).card ≤ 2 * (Nat.log 2 (10 - 4 + 1) + 1) ∧
      (ballRouter 4 3).cover 7 = dyadicCover 4 10 ∧
      (ballRouter 4 3).hitSlot (6 : Fin (2 ^ 4)) 7 = some 2 ∧
      (ballRouter 4 3).hitSlot (12 : Fin (2 ^ 4)) 7 = none ∧
      (((ballRouter 4 3).routedFuzzyPSI (G := ZMod 29) ![7] ![(6 : Fin (2 ^ 4))]).toOuterMeasure
          {t | t.output ≠ (ballRouter 4 3).fuzzyInter ![7] ![(6 : Fin (2 ^ 4))]}).toReal ≤
        5 / 29 ∧ (5 / 29 : ℝ) < 1 := by
  have hlog : Nat.log 2 (10 - 4 + 1) = 2 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hcov : dyadicCover 4 10 = {(0, 10), (1, 4), (2, 1)} := by
    unfold dyadicCover; rw [hlog]; decide
  have hcov7 : (ballRouter 4 3).cover 7 = dyadicCover 4 10 := rfl
  refine ⟨hcov, by rw [hcov]; rfl, by rw [hcov, hlog]; decide, hcov7, ?_, ?_, ?_, by norm_num⟩
  · exact (ballRouter 4 3).hitSlot_eq_some_iff.2 (by rw [hcov7, hcov]; decide)
  · exact (ballRouter 4 3).hitSlot_eq_none_iff.2 (by rw [ballRouter_near_iff]; decide)
  · have := ((ballRouter 4 3).routedFuzzyPSI_correct (G := ZMod 29) ![7]
      ![(6 : Fin (2 ^ 4))]).2
    simpa [ZMod.card] using this

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.ObliviousRouting
