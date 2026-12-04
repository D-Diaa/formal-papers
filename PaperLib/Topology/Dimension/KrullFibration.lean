module

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.PureDimension

/-!
# Topological Krull Dimension, Open-Closed Excision, and Locally Trivial Fibrations

Reusable Layer 3 infrastructure for `topologicalKrullDim` and `TauCeti.IsPureDimensional`:
1. **`WithBot ℕ∞` arithmetic and emptiness API**: `⊥ + d = ⊥`, finite-shift distribution over
   `max` and arbitrary `⨆` (including empty index types), left-base finite-shift cancellation with
   `⊥`/`⊤` sharpness witnesses, and `topologicalKrullDim X = ⊥ ↔ IsEmpty X`.
2. **Open-closed excision and pure dimension**: `Topology.IsClosedEmbedding.topologicalKrullDim_le`,
   `Topology.IsOpenEmbedding.topologicalKrullDim_le`, `HasOpenFullKrullDim` (every nonempty open
   trace of an irreducible component has full Krull dimension, stable under homeomorphism and open
   embeddings, automatic on $T_2$ spaces), open-closed excision
   `topologicalKrullDim X = max (topologicalKrullDim ↥U) (topologicalKrullDim ↥(Uᶜ))`, and exact
   Krull dimension of nonempty pure-dimensional spaces and their nonempty open subsets.
3. **Locally trivial fibrations and Deligne–Lusztig recurrence**: local-to-global relative Krull
   dimension over an open cover of the base, locally trivial fiber-bundle dimension and
   nonemptiness transfer, and combined open-closed excision-fibration bounds.
4. **Finite upper-set Alexandroff spaces**: $T_0$ and quasi-sobriety of finite upper-set posets,
   the order isomorphism `P ≃o IrreducibleCloseds P` via `a ↦ Set.Iic a`, preservation under
   products, concrete `[Nontrivial]` `AlexandroffChain n` of arbitrary finite Krull dimension
   `n` with product additivity `dim (AlexandroffChain m × AlexandroffChain n) = m + n`, and the
   Sierpiński sharpness counterexample `AlexandroffChain 1` where `HasOpenFullKrullDim` and
   open-closed excision fail (`0 < 1`).

## Main declarations

- `WithBot.bot_add_natCast`, `WithBot.max_add_natCast`, `WithBot.iSup_add_natCast`,
  `WithBot.natCast_add_le_natCast_add_iff`, `WithBot.natCast_add_inj`,
  `WithBot.top_add_one_eq_top_add_zero`, `WithBot.bot_add_one_eq_bot_add_zero`
- `topologicalKrullDim_eq_bot_iff`, `topologicalKrullDim_eq_bot`,
  `topologicalKrullDim_ne_bot_iff`, `bot_lt_topologicalKrullDim_iff`,
  `topologicalKrullDim_nonneg_iff`, `topologicalKrullDim_nonneg`
- `Topology.IsClosedEmbedding.topologicalKrullDim_le`,
  `Topology.IsOpenEmbedding.topologicalKrullDim_le`
- `HasOpenFullKrullDim`, `HasOpenFullKrullDim.homeomorph`, `HasOpenFullKrullDim.of_isOpenEmbedding`,
  `hasOpenFullKrullDim_iff_forall_of_isOpenEmbedding`, `HasOpenFullKrullDim.of_t2Space`,
  `topologicalKrullDim_eq_max_of_isOpen`, `topologicalKrullDim_eq_max_of_isClosed`
- `TauCeti.IsPureDimensional.topologicalKrullDim_eq`,
  `TauCeti.IsPureDimensional.topologicalKrullDim_isOpen_eq`
- `topologicalKrullDim_eq_add_of_openCover_preimage`,
  `topologicalKrullDim_le_add_of_openCover_preimage`,
  `topologicalKrullDim_eq_add_of_localTriv`, `nonempty_iff_of_localTriv`,
  `topologicalKrullDim_eq_max_add_of_isOpen_partition`,
  `topologicalKrullDim_le_add_of_isOpen_partition_le`
- `Topology.IsUpperSet.t0Space`, `Topology.IsUpperSet.quasiSober_of_finite`,
  `Topology.IsUpperSet.orderIsoIrreducibleCloseds`,
  `Topology.IsUpperSet.topologicalKrullDim_eq_krullDim`, `Topology.IsUpperSet.prod`,
  `AlexandroffChain`, `topologicalKrullDim_alexandroffChain`,
  `topologicalKrullDim_alexandroffChain_prod`, `sierpinski_excision_gap`,
  `not_hasOpenFullKrullDim_alexandroffChain_one`
-/

@[expose] public section

open Order Set Topology TopologicalSpace

/-! ### `WithBot ℕ∞` Arithmetic and Krull Emptiness API -/

namespace WithBot

/-- Bottom absorbs any natural-number shift in `WithBot ℕ∞`. -/
theorem bot_add_natCast (d : ℕ) : (⊥ : WithBot ℕ∞) + (d : WithBot ℕ∞) = ⊥ :=
  WithBot.bot_add _

/-- Finite natural-number shifts distribute over binary maxima in `WithBot ℕ∞`. -/
theorem max_add_natCast (a b : WithBot ℕ∞) (d : ℕ) :
    max a b + (d : WithBot ℕ∞) = max (a + d) (b + d) :=
  (max_add_add_right a b (d : WithBot ℕ∞)).symm

/-- Finite natural-number shifts distribute over arbitrary suprema in `WithBot ℕ∞`, including empty
index types. -/
theorem iSup_add_natCast {ι : Sort*} (f : ι → WithBot ℕ∞) (d : ℕ) :
    (⨆ i, f i) + (d : WithBot ℕ∞) = ⨆ i, (f i + (d : WithBot ℕ∞)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add_left (le_iSup f i) _)
  cases hs : ⨆ i, f i with
  | bot => simp
  | coe s =>
    cases s with
    | top =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add, WithBot.coe_top]
      refine ENat.WithBot.eq_top_iff_forall_ge.mpr (fun n ↦ ?_) |>.ge
      have hlt : (n : WithBot ℕ∞) < ⨆ i, f i := hs ▸ WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)
      obtain ⟨i, hi⟩ : ∃ i, ¬ f i ≤ n := by
        by_contra! hall
        exact hlt.not_ge (iSup_le hall)
      have hle : (n : WithBot ℕ∞) ≤ f i := (not_le.mp hi).le
      exact hle.trans
        ((le_add_of_nonneg_right (WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ d))).trans
          (le_iSup (fun j ↦ f j + (d : WithBot ℕ∞)) i))
    | coe m =>
      obtain ⟨i, hi⟩ : ∃ i, (m : WithBot ℕ∞) ≤ f i := by
        cases m with
        | zero =>
          have hbot : (⊥ : WithBot ℕ∞) < ⨆ i, f i := by rw [hs]; exact WithBot.bot_lt_coe _
          obtain ⟨i, hi⟩ : ∃ i, f i ≠ ⊥ := by
            by_contra! hall
            have hsup : (⨆ i, f i) = ⊥ := iSup_eq_bot.mpr hall
            rw [hsup] at hbot
            exact (lt_irrefl _) hbot
          refine ⟨i, ?_⟩
          cases hfi : f i with
          | bot => exact absurd hfi hi
          | coe v => exact WithBot.coe_le_coe.mpr bot_le
        | succ k =>
          have hlt : (k : WithBot ℕ∞) < ⨆ i, f i := by
            rw [hs]
            exact_mod_cast Nat.lt_succ_self k
          obtain ⟨i, hi⟩ : ∃ i, (k : WithBot ℕ∞) < f i := by
            by_contra! hall
            exact hlt.not_ge (iSup_le hall)
          refine ⟨i, ?_⟩
          cases hfi : f i with
          | bot =>
            rw [hfi] at hi
            exact absurd hi (not_lt_of_ge bot_le)
          | coe v =>
            rw [hfi] at hi
            cases v with
            | top => exact WithBot.coe_le_coe.mpr le_top
            | coe n =>
              have hkn : k < n := by exact_mod_cast hi
              exact_mod_cast Nat.succ_le_of_lt hkn
      have hle : (m : WithBot ℕ∞) + (d : WithBot ℕ∞) ≤ f i + (d : WithBot ℕ∞) :=
        add_le_add_left hi _
      exact hle.trans (le_iSup (fun j ↦ f j + (d : WithBot ℕ∞)) i)

/-- Left cancellation for finite natural-number shifts in `WithBot ℕ∞` away from `⊥` and `⊤`. -/
theorem natCast_add_le_natCast_add_iff {a : WithBot ℕ∞} (ha₀ : a ≠ ⊥) (ha₁ : a ≠ ⊤)
    {d₁ d₂ : ℕ} : a + (d₁ : WithBot ℕ∞) ≤ a + (d₂ : WithBot ℕ∞) ↔ d₁ ≤ d₂ := by
  cases a with
  | bot => exact absurd rfl ha₀
  | coe v =>
    cases v with
    | top => exact absurd rfl ha₁
    | coe k =>
      norm_cast
      exact Nat.add_le_add_iff_left

/-- Left injectivity for finite natural-number shifts in `WithBot ℕ∞` away from `⊥` and `⊤`. -/
theorem natCast_add_inj {a : WithBot ℕ∞} (ha₀ : a ≠ ⊥) (ha₁ : a ≠ ⊤) {d₁ d₂ : ℕ} :
    a + (d₁ : WithBot ℕ∞) = a + (d₂ : WithBot ℕ∞) ↔ d₁ = d₂ := by
  simp only [le_antisymm_iff, natCast_add_le_natCast_add_iff ha₀ ha₁]

/-- Sharpness of `natCast_add_inj` at `⊤`: adding distinct natural numbers to `⊤` collapses. -/
theorem top_add_one_eq_top_add_zero :
    (⊤ : WithBot ℕ∞) + (1 : WithBot ℕ∞) = (⊤ : WithBot ℕ∞) + (0 : WithBot ℕ∞) := by
  simp

/-- Sharpness of `natCast_add_inj` at `⊥`: adding distinct natural numbers to `⊥` collapses. -/
theorem bot_add_one_eq_bot_add_zero :
    (⊥ : WithBot ℕ∞) + (1 : WithBot ℕ∞) = (⊥ : WithBot ℕ∞) + (0 : WithBot ℕ∞) := by
  simp

end WithBot

section KrullEmptiness

variable {X : Type*} [TopologicalSpace X]

/-- The topological Krull dimension of a space equals `⊥` if and only if the space is empty. -/
@[simp]
theorem topologicalKrullDim_eq_bot_iff : topologicalKrullDim X = ⊥ ↔ IsEmpty X := by
  rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
  refine ⟨fun h ↦ ⟨fun x ↦
    h.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩,
    fun h ↦ ⟨fun Z ↦ h.false Z.isIrreducible.nonempty.some⟩⟩

/-- An empty topological space has Krull dimension `⊥`. -/
theorem topologicalKrullDim_eq_bot [IsEmpty X] : topologicalKrullDim X = ⊥ :=
  topologicalKrullDim_eq_bot_iff.mpr ‹_›

/-- The topological Krull dimension of a space is not `⊥` if and only if the space is nonempty. -/
theorem topologicalKrullDim_ne_bot_iff : topologicalKrullDim X ≠ ⊥ ↔ Nonempty X := by
  rw [ne_eq, topologicalKrullDim_eq_bot_iff, not_isEmpty_iff]

/-- The topological Krull dimension of a space strictly exceeds `⊥` if and only if it is
nonempty. -/
theorem bot_lt_topologicalKrullDim_iff : ⊥ < topologicalKrullDim X ↔ Nonempty X := by
  rw [bot_lt_iff_ne_bot, topologicalKrullDim_ne_bot_iff]

/-- The topological Krull dimension of a space is nonnegative if and only if it is nonempty. -/
theorem topologicalKrullDim_nonneg_iff : 0 ≤ topologicalKrullDim X ↔ Nonempty X := by
  rw [topologicalKrullDim, Order.krullDim_nonneg_iff]
  refine ⟨fun ⟨Z⟩ ↦ ⟨Z.isIrreducible.nonempty.some⟩,
    fun ⟨x⟩ ↦ ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩⟩

/-- Every nonempty topological space has nonnegative Krull dimension. -/
theorem topologicalKrullDim_nonneg [Nonempty X] : 0 ≤ topologicalKrullDim X :=
  topologicalKrullDim_nonneg_iff.mpr ‹_›

end KrullEmptiness

/-! ### Embeddings, `HasOpenFullKrullDim`, Open-Closed Excision, and Pure Dimension -/

/-- A topological space has full Krull dimension on nonempty open traces of components if every
nonempty open subset of an irreducible component has the same Krull dimension as the component. -/
def HasOpenFullKrullDim (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ Z ∈ irreducibleComponents X, ∀ U : Set X, IsOpen U → (Z ∩ U).Nonempty →
    topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z

section EmbeddingsAndExcision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed embedding does not increase topological Krull dimension. -/
theorem Topology.IsClosedEmbedding.topologicalKrullDim_le {f : Y → X} (hf : IsClosedEmbedding f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X :=
  hf.isInducing.topologicalKrullDim_le

/-- An open embedding does not increase topological Krull dimension. -/
theorem Topology.IsOpenEmbedding.topologicalKrullDim_le {f : Y → X} (hf : IsOpenEmbedding f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X :=
  hf.isInducing.topologicalKrullDim_le

/-- Definitional equality for `HasOpenFullKrullDim`. -/
theorem hasOpenFullKrullDim_def :
    HasOpenFullKrullDim X =
      (∀ Z ∈ irreducibleComponents X, ∀ U : Set X, IsOpen U → (Z ∩ U).Nonempty →
        topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z) :=
  rfl

/-- Characterization of `HasOpenFullKrullDim` in terms of irreducible components and open sets. -/
theorem hasOpenFullKrullDim_iff :
    HasOpenFullKrullDim X ↔
      ∀ Z ∈ irreducibleComponents X, ∀ U : Set X, IsOpen U → (Z ∩ U).Nonempty →
        topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z :=
  Iff.rfl

/-- Every empty topological space satisfies `HasOpenFullKrullDim`. -/
@[simp]
theorem hasOpenFullKrullDim_of_isEmpty [IsEmpty X] : HasOpenFullKrullDim X := by
  intro Z hZ
  obtain ⟨x, _⟩ := hZ.1.nonempty
  exact isEmptyElim x

/-- Every $T_2$ space satisfies `HasOpenFullKrullDim`, since its irreducible components are
singletons. -/
theorem HasOpenFullKrullDim.of_t2Space [T2Space X] : HasOpenFullKrullDim X := by
  intro Z hZ U _ hne
  obtain ⟨x, hxZ, hxU⟩ := hne
  have hZU : Z ∩ U = Z := inter_eq_left.mpr fun y hy ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ hxU
    · obtain ⟨V₁, V₂, hV₁, hV₂, hyV₁, hxV₂, hdisj⟩ := t2_separation hyx
      obtain ⟨z, _, hz₁, hz₂⟩ := hZ.1.isPreirreducible V₁ V₂ hV₁ hV₂ ⟨y, hy, hyV₁⟩ ⟨x, hxZ, hxV₂⟩
      exact (hdisj.le_bot ⟨hz₁, hz₂⟩).elim
  rw [hZU]

/-- `HasOpenFullKrullDim` is preserved under homeomorphisms. -/
theorem HasOpenFullKrullDim.homeomorph (hX : HasOpenFullKrullDim X) (e : X ≃ₜ Y) :
    HasOpenFullKrullDim Y := by
  intro C hC V hV hne
  have hpreC : e ⁻¹' C ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents hC e.isOpenEmbedding (by simpa using hC.1.nonempty)
  have hpreV : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
  have hne' : ((e ⁻¹' C) ∩ (e ⁻¹' V)).Nonempty := by
    obtain ⟨y, hyC, hyV⟩ := hne
    exact ⟨e.symm y, by simpa using hyC, by simpa using hyV⟩
  have h1 : ↥(e ⁻¹' C) ≃ₜ C := e.isEmbedding.homeomorphOfSubsetRange (by simp)
  have h2 : ↥(e ⁻¹' (C ∩ V)) ≃ₜ ↥(C ∩ V) := e.isEmbedding.homeomorphOfSubsetRange (by simp)
  rw [← h2.isHomeomorph.topologicalKrullDim_eq, ← h1.isHomeomorph.topologicalKrullDim_eq]
  exact hX (e ⁻¹' C) hpreC (e ⁻¹' V) hpreV hne'

/-- `HasOpenFullKrullDim` is invariant under homeomorphisms. -/
theorem Homeomorph.hasOpenFullKrullDim_iff (e : X ≃ₜ Y) :
    HasOpenFullKrullDim X ↔ HasOpenFullKrullDim Y :=
  ⟨fun h ↦ h.homeomorph e, fun h ↦ h.homeomorph e.symm⟩

/-- `HasOpenFullKrullDim` pulls back along open embeddings. -/
theorem HasOpenFullKrullDim.of_isOpenEmbedding (hX : HasOpenFullKrullDim X) {e : Y → X}
    (he : IsOpenEmbedding e) : HasOpenFullKrullDim Y := by
  intro C hC V hV hne
  obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (hC.1.image e he.continuous.continuousOn)
  have hZne : (Z ∩ Set.range e).Nonempty := by
    obtain ⟨y, hy⟩ := hC.1.nonempty
    exact ⟨e y, hCZ ⟨y, hy, rfl⟩, y, rfl⟩
  have hCeq : C = e ⁻¹' Z :=
    hC.eq_of_le (preimage_mem_irreducibleComponents hZ he hZne).1 (Set.image_subset_iff.mp hCZ)
  have heV_open : IsOpen (e '' V) := he.isOpenMap V hV
  have hZVne : (Z ∩ (e '' V)).Nonempty := by
    obtain ⟨y, hyC, hyV⟩ := hne
    exact ⟨e y, hCZ ⟨y, hyC, rfl⟩, y, hyV, rfl⟩
  have hpre_eq : e ⁻¹' (Z ∩ (e '' V)) = C ∩ V := by
    ext y
    simp [hCeq, he.injective.eq_iff]
  have hrange_eq : (Z ∩ (e '' V)) ∩ Set.range e = Z ∩ (e '' V) :=
    inter_eq_left.mpr (inter_subset_right.trans (Set.image_subset_range e V))
  have hdim_CV : topologicalKrullDim ↥(C ∩ V) = topologicalKrullDim ↥(Z ∩ (e '' V)) := by
    rw [← hpre_eq, he.isEmbedding.topologicalKrullDim_preimage, hrange_eq]
  have hdim_C : topologicalKrullDim C = topologicalKrullDim ↥(Z ∩ Set.range e) := by
    rw [hCeq, he.isEmbedding.topologicalKrullDim_preimage]
  rw [hdim_CV, hdim_C, hX Z hZ (e '' V) heV_open hZVne, hX Z hZ (Set.range e) he.isOpen_range hZne]

private lemma isOpenEmbedding_subtype_inter_of_isOpen {A W : Set X} (hW : IsOpen W) :
    IsOpenEmbedding (fun v : ↥(A ∩ W) ↦ (⟨v.1, v.2.1⟩ : A)) := by
  have hS : IsOpen (Subtype.val ⁻¹' W : Set A) := hW.preimage continuous_subtype_val
  let e : ↥(A ∩ W) ≃ₜ ↥(Subtype.val ⁻¹' W : Set A) :=
    { toFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact hS.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Given open embeddings covering `X`, `HasOpenFullKrullDim X` holds if and only if each domain
satisfies `HasOpenFullKrullDim`. -/
theorem hasOpenFullKrullDim_iff_forall_of_isOpenEmbedding {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (e : ∀ i, Y i → X) (he : ∀ i, IsOpenEmbedding (e i))
    (hcover : ∀ x, ∃ i, x ∈ Set.range (e i)) :
    HasOpenFullKrullDim X ↔ ∀ i, HasOpenFullKrullDim (Y i) := by
  refine ⟨fun hX i ↦ hX.of_isOpenEmbedding (he i), fun hY Z hZ U hU hne ↦ ?_⟩
  obtain ⟨x, hxZ, hxU⟩ := hne
  obtain ⟨i₀, hi₀⟩ := hcover x
  have hpair : ∀ i, (Z ∩ Set.range (e i)).Nonempty →
      topologicalKrullDim ↥(Z ∩ Set.range (e i)) =
        topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := by
    intro i hi
    have hZ_open_i : IsOpen (Subtype.val ⁻¹' Set.range (e i) : Set Z) :=
      (he i).isOpen_range.preimage continuous_subtype_val
    have hZ_open_i₀ : IsOpen (Subtype.val ⁻¹' Set.range (e i₀) : Set Z) :=
      (he i₀).isOpen_range.preimage continuous_subtype_val
    have : IrreducibleSpace Z := Subtype.irreducibleSpace hZ.1
    obtain ⟨⟨z, hzZ⟩, _, hz_i, hz_i₀⟩ :=
      (IrreducibleSpace.isIrreducible_univ Z).isPreirreducible _ _ hZ_open_i hZ_open_i₀
        (by obtain ⟨w, hwZ, hwi⟩ := hi; exact ⟨⟨w, hwZ⟩, trivial, hwi⟩)
        ⟨⟨x, hxZ⟩, trivial, hi₀⟩
    have hne_both : (Z ∩ (Set.range (e i) ∩ Set.range (e i₀))).Nonempty :=
      ⟨z, hzZ, hz_i, hz_i₀⟩
    have hci : e i ⁻¹' Z ∈ irreducibleComponents (Y i) :=
      preimage_mem_irreducibleComponents hZ (he i) hi
    have hci₀ : e i₀ ⁻¹' Z ∈ irreducibleComponents (Y i₀) :=
      preimage_mem_irreducibleComponents hZ (he i₀) ⟨x, hxZ, hi₀⟩
    have h_left : topologicalKrullDim ↥(Z ∩ (Set.range (e i) ∩ Set.range (e i₀))) =
        topologicalKrullDim ↥(Z ∩ Set.range (e i)) := by
      have hrng_i : (Z ∩ Set.range (e i₀)) ∩ Set.range (e i) =
          Z ∩ (Set.range (e i) ∩ Set.range (e i₀)) := by
        ext w; exact ⟨fun ⟨⟨hwZ, hwi₀⟩, hwi⟩ ↦ ⟨hwZ, hwi, hwi₀⟩,
          fun ⟨hwZ, hwi, hwi₀⟩ ↦ ⟨⟨hwZ, hwi₀⟩, hwi⟩⟩
      have hne_i : ((e i ⁻¹' Z) ∩ (e i ⁻¹' Set.range (e i₀))).Nonempty := by
        obtain ⟨w, hwZ, ⟨y, hy⟩, hwi₀⟩ := hne_both
        exact ⟨y, by simpa [hy] using hwZ, by simpa [hy] using hwi₀⟩
      rw [← hrng_i, ← (he i).isEmbedding.topologicalKrullDim_preimage]
      change topologicalKrullDim ↥((e i ⁻¹' Z) ∩ (e i ⁻¹' Set.range (e i₀))) = _
      rw [hY i _ hci _ ((he i₀).isOpen_range.preimage (he i).continuous) hne_i,
        (he i).isEmbedding.topologicalKrullDim_preimage]
    have h_right : topologicalKrullDim ↥(Z ∩ (Set.range (e i) ∩ Set.range (e i₀))) =
        topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := by
      have hrng_i₀ : (Z ∩ Set.range (e i)) ∩ Set.range (e i₀) =
          Z ∩ (Set.range (e i) ∩ Set.range (e i₀)) := by
        ext w; simp [and_assoc]
      have hne_i₀ : ((e i₀ ⁻¹' Z) ∩ (e i₀ ⁻¹' Set.range (e i))).Nonempty := by
        obtain ⟨w, hwZ, hwi, ⟨y, hy⟩⟩ := hne_both
        exact ⟨y, by simpa [hy] using hwZ, by simpa [hy] using hwi⟩
      rw [← hrng_i₀, ← (he i₀).isEmbedding.topologicalKrullDim_preimage]
      change topologicalKrullDim ↥((e i₀ ⁻¹' Z) ∩ (e i₀ ⁻¹' Set.range (e i))) = _
      rw [hY i₀ _ hci₀ _ ((he i).isOpen_range.preimage (he i₀).continuous) hne_i₀,
        (he i₀).isEmbedding.topologicalKrullDim_preimage]
    rw [← h_left, h_right]
  let I := {i : ι // (Z ∩ Set.range (e i)).Nonempty}
  have : Nonempty I := ⟨⟨i₀, x, hxZ, hi₀⟩⟩
  have hZ_dim : topologicalKrullDim Z = topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun j : I ↦ (fun v : ↥(Z ∩ Set.range (e j.1)) ↦ (⟨v.1, v.2.1⟩ : Z)))
      (fun j ↦ isOpenEmbedding_subtype_inter_of_isOpen (he j.1).isOpen_range)
      (fun ⟨z, hzZ⟩ ↦ by
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨⟨j, z, hzZ, hj⟩, ⟨z, hzZ, hj⟩, rfl⟩)]
    have hterm : ∀ j : I, topologicalKrullDim ↥(Z ∩ Set.range (e j.1)) =
        topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := fun j ↦ hpair j.1 j.2
    simp_rw [hterm, iSup_const]
  let J := {i : ι // (Z ∩ U ∩ Set.range (e i)).Nonempty}
  have : Nonempty J := ⟨⟨i₀, x, ⟨hxZ, hxU⟩, hi₀⟩⟩
  have hZU_dim : topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun j : J ↦ (fun v : ↥((Z ∩ U) ∩ Set.range (e j.1)) ↦ (⟨v.1, v.2.1⟩ : ↥(Z ∩ U))))
      (fun j ↦ isOpenEmbedding_subtype_inter_of_isOpen (he j.1).isOpen_range)
      (fun ⟨z, hz⟩ ↦ by
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨⟨j, z, hz, hj⟩, ⟨z, hz, hj⟩, rfl⟩)]
    have hterm : ∀ j : J, topologicalKrullDim ↥((Z ∩ U) ∩ Set.range (e j.1)) =
        topologicalKrullDim ↥(Z ∩ Set.range (e i₀)) := by
      intro j
      obtain ⟨w, ⟨hwZ, hwU⟩, hwj⟩ := j.2
      have hcj : e j.1 ⁻¹' Z ∈ irreducibleComponents (Y j.1) :=
        preimage_mem_irreducibleComponents hZ (he j.1) ⟨w, hwZ, hwj⟩
      have hne_U : ((e j.1 ⁻¹' Z) ∩ (e j.1 ⁻¹' U)).Nonempty := by
        obtain ⟨y, hy⟩ := hwj
        exact ⟨y, by simpa [hy] using hwZ, by simpa [hy] using hwU⟩
      have h_eq : topologicalKrullDim ↥((Z ∩ U) ∩ Set.range (e j.1)) =
          topologicalKrullDim ↥(Z ∩ Set.range (e j.1)) := by
        rw [← (he j.1).isEmbedding.topologicalKrullDim_preimage]
        change topologicalKrullDim ↥((e j.1 ⁻¹' Z) ∩ (e j.1 ⁻¹' U)) = _
        rw [hY j.1 _ hcj _ (hU.preimage (he j.1).continuous) hne_U,
          (he j.1).isEmbedding.topologicalKrullDim_preimage]
      rw [h_eq, hpair j.1 ⟨w, hwZ, hwj⟩]
    simp_rw [hterm, iSup_const]
  rw [hZU_dim, hZ_dim]

/-- Open-closed excision for topological Krull dimension: under `HasOpenFullKrullDim X`, the Krull
dimension of `X` equals the maximum of the Krull dimensions of any open subset `U` and its closed
complement `Uᶜ`. -/
theorem topologicalKrullDim_eq_max_of_isOpen (hX : HasOpenFullKrullDim X) {U : Set X}
    (hU : IsOpen U) :
    topologicalKrullDim X = max (topologicalKrullDim ↥U) (topologicalKrullDim ↥(Uᶜ)) := by
  refine le_antisymm ?_ (max_le (topologicalKrullDim_subspace_le X U)
    (topologicalKrullDim_subspace_le X (Uᶜ)))
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents X]
  refine iSup_le fun Z ↦ ?_
  by_cases hne : (Z.1 ∩ U).Nonempty
  · rw [← hX Z.1 Z.2 U hU hne]
    exact ((IsEmbedding.inclusion inter_subset_right).isInducing.topologicalKrullDim_le).trans
      (le_max_left _ _)
  · have hsub : Z.1 ⊆ Uᶜ := fun x hx hxu ↦ hne ⟨x, hx, hxu⟩
    exact ((IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans
      (le_max_right _ _)

/-- Closed-open excision corollary for topological Krull dimension: under `HasOpenFullKrullDim X`,
for any closed subset `F`, `topologicalKrullDim X = max (topologicalKrullDim ↥(Fᶜ))
(topologicalKrullDim ↥F)`. -/
theorem topologicalKrullDim_eq_max_of_isClosed (hX : HasOpenFullKrullDim X) {F : Set X}
    (hF : IsClosed F) :
    topologicalKrullDim X = max (topologicalKrullDim ↥(Fᶜ)) (topologicalKrullDim ↥F) := by
  rw [topologicalKrullDim_eq_max_of_isOpen hX hF.isOpen_compl, compl_compl]

end EmbeddingsAndExcision

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Every nonempty pure-dimensional space of dimension `d` has topological Krull dimension `d`. -/
theorem IsPureDimensional.topologicalKrullDim_eq [Nonempty X] {d : ℕ}
    (hX : IsPureDimensional d X) : topologicalKrullDim X = d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (irreducibleComponents X) :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
  have hterm : ∀ C : irreducibleComponents X, topologicalKrullDim C.1 = (d : WithBot ℕ∞) :=
    fun C ↦ isPureDimensional_iff.mp hX C.1 C.2
  simp_rw [hterm, iSup_const]

/-- Under `HasOpenFullKrullDim X`, any open subset of a pure-dimensional space of dimension `d` is
itself pure-dimensional of dimension `d`. -/
theorem IsPureDimensional.of_isOpen {d : ℕ} (hX : IsPureDimensional d X)
    (hfull : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U) :
    IsPureDimensional d ↥U :=
  hX.of_isOpenEmbedding hfull hU.isOpenEmbedding_subtypeVal

/-- Under `HasOpenFullKrullDim X`, any nonempty open subset `U` of a pure-dimensional space `X` has
the same topological Krull dimension as `X`. -/
theorem IsPureDimensional.topologicalKrullDim_isOpen_eq {d : ℕ} (hX : IsPureDimensional d X)
    (hfull : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    topologicalKrullDim ↥U = topologicalKrullDim X := by
  have : Nonempty ↥U := hne.to_subtype
  have : Nonempty X := ⟨hne.some⟩
  rw [(hX.of_isOpen hfull hU).topologicalKrullDim_eq, hX.topologicalKrullDim_eq]

/-- Under `HasOpenFullKrullDim X`, any nonempty open subset `U` of a `d`-pure-dimensional space has
topological Krull dimension `d`. -/
theorem IsPureDimensional.topologicalKrullDim_isOpen_eq_natCast {d : ℕ}
    (hX : IsPureDimensional d X) (hfull : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : topologicalKrullDim ↥U = d := by
  have : Nonempty ↥U := hne.to_subtype
  exact (hX.of_isOpen hfull hU).topologicalKrullDim_eq

end TauCeti

/-! ### Relative Krull Dimension of Locally Trivial Fibrations and Deligne–Lusztig Recurrence -/

section Fibrations

/-- Local-to-global relative Krull dimension: if `p : E → B` is continuous, `(U : ι → Set B)` is
an open cover of `B`, and every preimage `p ⁻¹' U i` has Krull dimension equal to
`topologicalKrullDim ↥(U i) + d`, then `topologicalKrullDim E = topologicalKrullDim B + d`. -/
theorem topologicalKrullDim_eq_add_of_openCover_preimage {E B ι : Type*} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) (hp : Continuous p) (U : ι → Set B)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ) (d : ℕ)
    (hdim : ∀ i, topologicalKrullDim ↥(p ⁻¹' U i) = topologicalKrullDim ↥(U i) + d) :
    topologicalKrullDim E = topologicalKrullDim B + d := by
  have hB : topologicalKrullDim B = ⨆ i, topologicalKrullDim ↥(U i) :=
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun i (x : ↥(U i)) ↦ x.1) (fun i ↦ (hU i).isOpenEmbedding_subtypeVal)
      (fun b ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ b)
        exact ⟨i, ⟨b, hi⟩, rfl⟩)
  have hE : topologicalKrullDim E = ⨆ i, topologicalKrullDim ↥(p ⁻¹' U i) :=
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun i (x : ↥(p ⁻¹' U i)) ↦ x.1)
      (fun i ↦ ((hU i).preimage hp).isOpenEmbedding_subtypeVal)
      (fun e ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ (p e))
        exact ⟨i, ⟨e, hi⟩, rfl⟩)
  rw [hE, hB, WithBot.iSup_add_natCast]
  exact iSup_congr hdim

/-- Local-to-global relative Krull dimension upper bound: if `p : E → B` is continuous,
`(U : ι → Set B)` is an open cover of `B`, and every preimage `p ⁻¹' U i` satisfies
`topologicalKrullDim ↥(p ⁻¹' U i) ≤ topologicalKrullDim ↥(U i) + d`, then
`topologicalKrullDim E ≤ topologicalKrullDim B + d`. -/
theorem topologicalKrullDim_le_add_of_openCover_preimage {E B ι : Type*} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) (hp : Continuous p) (U : ι → Set B)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ) (d : ℕ)
    (hdim : ∀ i, topologicalKrullDim ↥(p ⁻¹' U i) ≤ topologicalKrullDim ↥(U i) + d) :
    topologicalKrullDim E ≤ topologicalKrullDim B + d := by
  have hB : topologicalKrullDim B = ⨆ i, topologicalKrullDim ↥(U i) :=
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun i (x : ↥(U i)) ↦ x.1) (fun i ↦ (hU i).isOpenEmbedding_subtypeVal)
      (fun b ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ b)
        exact ⟨i, ⟨b, hi⟩, rfl⟩)
  have hE : topologicalKrullDim E = ⨆ i, topologicalKrullDim ↥(p ⁻¹' U i) :=
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun i (x : ↥(p ⁻¹' U i)) ↦ x.1)
      (fun i ↦ ((hU i).preimage hp).isOpenEmbedding_subtypeVal)
      (fun e ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ (p e))
        exact ⟨i, ⟨e, hi⟩, rfl⟩)
  rw [hE, hB, WithBot.iSup_add_natCast]
  exact iSup_mono hdim

/-- Locally trivial fiber-bundle Krull dimension: if `p : E → B` is continuous and trivializes
over an open cover `(U : ι → Set B)` via homeomorphisms `e i : ↥(p ⁻¹' U i) ≃ₜ ↥(U i) × F`
whose product slices satisfy `topologicalKrullDim (↥(U i) × F) = topologicalKrullDim ↥(U i) + d`,
then `topologicalKrullDim E = topologicalKrullDim B + d`. -/
theorem topologicalKrullDim_eq_add_of_localTriv {E B F ι : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] (p : E → B) (hp : Continuous p) (U : ι → Set B)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ)
    (e : ∀ i, ↥(p ⁻¹' U i) ≃ₜ ↥(U i) × F) (d : ℕ)
    (hprod : ∀ i, topologicalKrullDim (↥(U i) × F) = topologicalKrullDim ↥(U i) + d) :
    topologicalKrullDim E = topologicalKrullDim B + d :=
  topologicalKrullDim_eq_add_of_openCover_preimage p hp U hU hcover d fun i ↦
    ((e i).isHomeomorph.topologicalKrullDim_eq).trans (hprod i)

/-- Nonemptiness transfer for a locally trivial fibration with nonempty fiber `F`: `E` is nonempty
if and only if `B` is nonempty. -/
theorem nonempty_iff_of_localTriv {E B F ι : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] [Nonempty F] (p : E → B) (U : ι → Set B) (hcover : (⋃ i, U i) = univ)
    (e : ∀ i, ↥(p ⁻¹' U i) ≃ₜ ↥(U i) × F) : Nonempty E ↔ Nonempty B := by
  refine ⟨Nonempty.map p, fun ⟨b⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ b)
  obtain ⟨f⟩ := ‹Nonempty F›
  exact ⟨((e i).symm (⟨b, hi⟩, f)).1⟩

/-- Deligne–Lusztig excision-fibration recurrence: if `HasOpenFullKrullDim X`, `U` is open in `X`,
`topologicalKrullDim ↥U = topologicalKrullDim B₁ + d`, and
`topologicalKrullDim ↥(Uᶜ) = topologicalKrullDim B₂ + d`, then
`topologicalKrullDim X = max (topologicalKrullDim B₁) (topologicalKrullDim B₂) + d`. -/
theorem topologicalKrullDim_eq_max_add_of_isOpen_partition {X B₁ B₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace B₁] [TopologicalSpace B₂]
    (hX : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U) (d : ℕ)
    (hdimU : topologicalKrullDim ↥U = topologicalKrullDim B₁ + d)
    (hdimUc : topologicalKrullDim ↥(Uᶜ) = topologicalKrullDim B₂ + d) :
    topologicalKrullDim X = max (topologicalKrullDim B₁) (topologicalKrullDim B₂) + d := by
  rw [topologicalKrullDim_eq_max_of_isOpen hX hU, hdimU, hdimUc, WithBot.max_add_natCast]

/-- Upper-bound form of the Deligne–Lusztig excision-fibration recurrence. -/
theorem topologicalKrullDim_le_max_add_of_isOpen_partition {X B₁ B₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace B₁] [TopologicalSpace B₂]
    (hX : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U) (d : ℕ)
    (hdimU : topologicalKrullDim ↥U ≤ topologicalKrullDim B₁ + d)
    (hdimUc : topologicalKrullDim ↥(Uᶜ) ≤ topologicalKrullDim B₂ + d) :
    topologicalKrullDim X ≤ max (topologicalKrullDim B₁) (topologicalKrullDim B₂) + d := by
  rw [topologicalKrullDim_eq_max_of_isOpen hX hU, WithBot.max_add_natCast]
  exact max_le_max hdimU hdimUc

/-- Inductive upper-bound step for the Deligne–Lusztig recurrence, valid uniformly for all
`a : WithBot ℕ∞` including `a = ⊥`. -/
theorem topologicalKrullDim_le_add_of_isOpen_partition_le {X B₁ B₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace B₁] [TopologicalSpace B₂]
    (hX : HasOpenFullKrullDim X) {U : Set X} (hU : IsOpen U) {a : WithBot ℕ∞}
    {d m₁ m₂ n : ℕ}
    (hdimU : topologicalKrullDim ↥U ≤ topologicalKrullDim B₁ + d)
    (hdimUc : topologicalKrullDim ↥(Uᶜ) ≤ topologicalKrullDim B₂ + d)
    (hB₁ : topologicalKrullDim B₁ ≤ a + m₁) (hB₂ : topologicalKrullDim B₂ ≤ a + m₂)
    (hm₁ : m₁ + d ≤ n) (hm₂ : m₂ + d ≤ n) :
    topologicalKrullDim X ≤ a + n := by
  refine (topologicalKrullDim_le_max_add_of_isOpen_partition hX hU d hdimU hdimUc).trans ?_
  rw [WithBot.max_add_natCast]
  refine max_le ?_ ?_
  · calc topologicalKrullDim B₁ + (d : WithBot ℕ∞)
        ≤ (a + (m₁ : WithBot ℕ∞)) + (d : WithBot ℕ∞) := add_le_add_left hB₁ _
      _ = a + ((m₁ + d : ℕ) : WithBot ℕ∞) := by rw [add_assoc, Nat.cast_add]
      _ ≤ a + (n : WithBot ℕ∞) :=
        add_le_add_right (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hm₁)) a
  · calc topologicalKrullDim B₂ + (d : WithBot ℕ∞)
        ≤ (a + (m₂ : WithBot ℕ∞)) + (d : WithBot ℕ∞) := add_le_add_left hB₂ _
      _ = a + ((m₂ + d : ℕ) : WithBot ℕ∞) := by rw [add_assoc, Nat.cast_add]
      _ ≤ a + (n : WithBot ℕ∞) :=
        add_le_add_right (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hm₂)) a

end Fibrations

/-! ### Finite Upper-Set Alexandroff Posets, Product Additivity, and Sierpiński Sharpness -/

namespace Topology.IsUpperSet

section PartialOrder

variable {P Q : Type*} [PartialOrder P] [TopologicalSpace P] [Topology.IsUpperSet P]

/-- Every partial order equipped with the upper-set Alexandroff topology is $T_0$. -/
instance (priority := 100) t0Space : T0Space P :=
  ⟨fun _ _ h ↦ le_antisymm (specializes_iff_le.mp h.symm.specializes)
    (specializes_iff_le.mp h.specializes)⟩

/-- In a finite partial order with the upper-set topology, every irreducible closed subset is a
principal lower set `Set.Iic a`. -/
theorem irreducibleClosed_eq_Iic [Finite P] (s : IrreducibleCloseds P) :
    ∃ a : P, (s : Set P) = Set.Iic a := by
  obtain ⟨a, ha, hmax⟩ := (s : Set P).toFinite.exists_maximal s.isIrreducible.nonempty
  refine ⟨a, Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)⟩
  · have hUa : IsOpen (Set.Ici a) := isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a)
    have hUb : IsOpen (Set.Ici b) := isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici b)
    obtain ⟨c, hcs, hca, hcb⟩ := s.isIrreducible.isPreirreducible (Set.Ici a) (Set.Ici b) hUa hUb
      ⟨a, ha, le_rfl⟩ ⟨b, hb, le_rfl⟩
    exact hcb.trans (hmax hcs hca)
  · exact (isClosed_iff_isLower.mp s.isClosed) hb ha

/-- Every finite partial order equipped with the upper-set topology is quasi-sober. -/
instance (priority := 100) quasiSober_of_finite [Finite P] : QuasiSober P where
  sober hs hc := by
    obtain ⟨a, ha⟩ := irreducibleClosed_eq_Iic ⟨_, hs, hc⟩
    exact ⟨a, by rw [IsGenericPoint, closure_singleton]; exact ha.symm⟩

/-- For a finite partial order `P` equipped with the upper-set topology, `a ↦ Set.Iic a` defines
an order isomorphism `P ≃o IrreducibleCloseds P`. -/
noncomputable def orderIsoIrreducibleCloseds [Finite P] : P ≃o IrreducibleCloseds P where
  toFun a := ⟨Set.Iic a, closure_singleton (a := a) ▸ isIrreducible_singleton.closure,
    isClosed_iff_isLower.mpr (IsLowerSet.Iic a)⟩
  invFun s := (irreducibleClosed_eq_Iic s).choose
  left_inv a := by
    have hIic : Set.Iic a = Set.Iic (irreducibleClosed_eq_Iic
      ⟨Set.Iic a, closure_singleton (a := a) ▸ isIrreducible_singleton.closure,
        isClosed_iff_isLower.mpr (IsLowerSet.Iic a)⟩).choose :=
      (irreducibleClosed_eq_Iic
        ⟨Set.Iic a, closure_singleton (a := a) ▸ isIrreducible_singleton.closure,
          isClosed_iff_isLower.mpr (IsLowerSet.Iic a)⟩).choose_spec
    exact le_antisymm (Iic_subset_Iic.mp hIic.ge) (Iic_subset_Iic.mp hIic.subset)
  right_inv s := by
    apply IrreducibleCloseds.ext
    exact ((irreducibleClosed_eq_Iic s).choose_spec).symm
  map_rel_iff' := Iic_subset_Iic

@[simp]
theorem coe_orderIsoIrreducibleCloseds_apply [Finite P] (a : P) :
    (orderIsoIrreducibleCloseds a : Set P) = Set.Iic a :=
  rfl

@[simp]
theorem orderIsoIrreducibleCloseds_symm_apply [Finite P] (s : IrreducibleCloseds P) :
    Set.Iic (orderIsoIrreducibleCloseds.symm s) = (s : Set P) :=
  ((irreducibleClosed_eq_Iic s).choose_spec).symm

/-- The topological Krull dimension of a finite upper-set partial order equals its order-theoretic
Krull dimension. -/
theorem topologicalKrullDim_eq_krullDim [Finite P] :
    topologicalKrullDim P = Order.krullDim P := by
  rw [topologicalKrullDim]
  exact (Order.krullDim_eq_of_orderIso (orderIsoIrreducibleCloseds (P := P))).symm

end PartialOrder

section Prod

variable {P Q : Type*} [Preorder P] [Preorder Q] [TopologicalSpace P] [TopologicalSpace Q]
  [Topology.IsUpperSet P] [Topology.IsUpperSet Q]

/-- The product topology on two upper-set topological preorders is the upper-set topology on the
product preorder. -/
instance prod : Topology.IsUpperSet (P × Q) :=
  Topology.isUpperSet_iff_nhds.mpr fun (p, q) ↦ by
    rw [nhds_prod_eq, nhds_eq_principal_Ici, nhds_eq_principal_Ici, Filter.prod_principal_principal,
      Set.Ici_prod_Ici]

end Prod

/-- Product Krull dimension formula for two finite upper-set partial orders: the topological Krull
dimension of `P × Q` equals `Order.krullDim (P × Q)`. -/
theorem topologicalKrullDim_prod {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] [TopologicalSpace P] [TopologicalSpace Q]
    [Topology.IsUpperSet P] [Topology.IsUpperSet Q] :
    topologicalKrullDim (P × Q) = Order.krullDim (P × Q) :=
  topologicalKrullDim_eq_krullDim

end Topology.IsUpperSet

/-- Finite chain `Fin (n + 1)` equipped with the upper-set Alexandroff topology (`IsOpen U ↔
IsUpperSet U`). -/
def AlexandroffChain (n : ℕ) : Type := Fin (n + 1)

namespace AlexandroffChain

/-- Order-embedding constructor from `Fin (n + 1)` to `AlexandroffChain n`. -/
def mk (n : ℕ) : Fin (n + 1) → AlexandroffChain n := id

/-- Underlying coordinate in `Fin (n + 1)` of an element of `AlexandroffChain n`. -/
def val {n : ℕ} : AlexandroffChain n → Fin (n + 1) := id

@[simp]
theorem val_mk {n : ℕ} (i : Fin (n + 1)) : (mk n i).val = i := rfl

@[simp]
theorem mk_val {n : ℕ} (x : AlexandroffChain n) : mk n x.val = x := rfl

instance (n : ℕ) : PartialOrder (AlexandroffChain n) :=
  inferInstanceAs (PartialOrder (Fin (n + 1)))

instance (n : ℕ) : Fintype (AlexandroffChain n) :=
  inferInstanceAs (Fintype (Fin (n + 1)))

instance (n : ℕ) : Nonempty (AlexandroffChain n) :=
  inferInstanceAs (Nonempty (Fin (n + 1)))

instance (n : ℕ) [NeZero n] : Nontrivial (AlexandroffChain n) :=
  ⟨⟨mk n 0, mk n ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩, by
    intro h
    have h01 : (0 : Fin (n + 1)).1 = (⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :
        Fin (n + 1)).1 := congrArg (fun z : AlexandroffChain n ↦ z.val.1) h
    simp at h01⟩⟩

instance (n : ℕ) : TopologicalSpace (AlexandroffChain n) :=
  Topology.upperSet (Fin (n + 1))

instance (n : ℕ) : Topology.IsUpperSet (AlexandroffChain n) :=
  ⟨rfl⟩

/-- Order isomorphism between `AlexandroffChain n` and `Fin (n + 1)`. -/
def orderIsoFin (n : ℕ) : AlexandroffChain n ≃o Fin (n + 1) :=
  OrderIso.refl _

@[simp]
theorem orderIsoFin_apply {n : ℕ} (x : AlexandroffChain n) :
    orderIsoFin n x = x.val := rfl

@[simp]
theorem orderIsoFin_symm_apply {n : ℕ} (i : Fin (n + 1)) :
    (orderIsoFin n).symm i = mk n i := rfl

end AlexandroffChain

private lemma krullDim_fin_succ (n : ℕ) : Order.krullDim (Fin (n + 1)) = n := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    have hinj : Function.Injective p := p.strictMono.injective
    have hcard : p.length + 1 ≤ n + 1 := by
      simpa using Fintype.card_le_of_injective p hinj
    exact WithBot.coe_le_coe.mpr
      (WithTop.coe_le_coe.mpr (Nat.le_of_add_le_add_right hcard))
  · refine Order.le_krullDim_iff.mpr ?_
    refine ⟨⟨n, fun i ↦ i, fun i ↦ Fin.castSucc_lt_succ⟩, rfl⟩

private lemma krullDim_fin_succ_prod (m n : ℕ) :
    Order.krullDim (Fin (m + 1) × Fin (n + 1)) = (m : WithBot ℕ∞) + n := by
  have hcast : ((m + n : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + n := by
    rw [Nat.cast_add]
  rw [← hcast]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    let f : Fin (m + 1) × Fin (n + 1) → ℕ := fun z ↦ z.1.1 + z.2.1
    have hf : StrictMono f := by
      intro a b hab
      rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Nat.add_lt_add_of_lt_of_le h1 h2
      · exact Nat.add_lt_add_of_le_of_lt h1 h2
    have hbound : ∀ k : Fin (p.length + 1), k.1 ≤ f (p k) := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k < p.length + 1 := Nat.lt_of_succ_lt hk
        have hstep : f (p ⟨k, hk'⟩) < f (p ⟨k + 1, hk⟩) :=
          hf (p.step ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
        exact Nat.succ_le_of_lt ((ih hk').trans_lt hstep)
    have hlen : p.length ≤ f p.last := hbound (Fin.last p.length)
    have hflast : f p.last ≤ m + n :=
      Nat.add_le_add (Nat.lt_succ_iff.mp p.last.1.isLt) (Nat.lt_succ_iff.mp p.last.2.isLt)
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (hlen.trans hflast))
  · refine Order.le_krullDim_iff.mpr ?_
    let g : Fin (m + n + 1) → Fin (m + 1) × Fin (n + 1) := fun k ↦
      if h : k.1 ≤ m then (⟨k.1, Nat.lt_succ_of_le h⟩, 0)
      else (⟨m, Nat.lt_succ_self m⟩, ⟨k.1 - m, by omega⟩)
    refine ⟨⟨m + n, g, fun ⟨k, hk⟩ ↦ ?_⟩, rfl⟩
    dsimp [g]
    by_cases h1 : k + 1 ≤ m
    · have h0 : k ≤ m := Nat.le_of_succ_le h1
      simp only [h0, h1, ↓reduceDIte]
      exact Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self k, le_rfl⟩)
    · by_cases h0 : k ≤ m
      · simp only [h0, h1, ↓reduceDIte]
        refine Prod.lt_iff.mpr (Or.inr ⟨by change k ≤ m; exact h0, ?_⟩)
        change 0 < k + 1 - m
        omega
      · have hk1 : ¬ k + 1 ≤ m := fun hc ↦ h0 (Nat.le_of_succ_le hc)
        simp only [h0, hk1, ↓reduceDIte]
        refine Prod.lt_iff.mpr (Or.inr ⟨le_rfl, ?_⟩)
        change k - m < k + 1 - m
        omega

/-- Every finite Alexandroff chain `AlexandroffChain n` has topological Krull dimension `n`. -/
theorem topologicalKrullDim_alexandroffChain (n : ℕ) :
    topologicalKrullDim (AlexandroffChain n) = n := by
  rw [Topology.IsUpperSet.topologicalKrullDim_eq_krullDim,
    Order.krullDim_eq_of_orderIso (AlexandroffChain.orderIsoFin n), krullDim_fin_succ]

/-- Product additivity on finite Alexandroff chains: for all `m, n : ℕ`,
`topologicalKrullDim (AlexandroffChain m × AlexandroffChain n) = m + n`. -/
theorem topologicalKrullDim_alexandroffChain_prod (m n : ℕ) :
    topologicalKrullDim (AlexandroffChain m × AlexandroffChain n) =
      (m : WithBot ℕ∞) + n := by
  let e : AlexandroffChain m × AlexandroffChain n ≃o Fin (m + 1) × Fin (n + 1) :=
    { toEquiv := (AlexandroffChain.orderIsoFin m).toEquiv.prodCongr
        (AlexandroffChain.orderIsoFin n).toEquiv
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [Topology.IsUpperSet.topologicalKrullDim_prod, Order.krullDim_eq_of_orderIso e,
    krullDim_fin_succ_prod]

/-- Relative product formula on finite Alexandroff chains:
`topologicalKrullDim (AlexandroffChain m × AlexandroffChain n) =
topologicalKrullDim (AlexandroffChain m) + n`. -/
theorem topologicalKrullDim_alexandroffChain_prod_eq_add (m n : ℕ) :
    topologicalKrullDim (AlexandroffChain m × AlexandroffChain n) =
      topologicalKrullDim (AlexandroffChain m) + n := by
  rw [topologicalKrullDim_alexandroffChain_prod, topologicalKrullDim_alexandroffChain]

/-- Open subsets of the two-point Sierpiński space `AlexandroffChain 1` are precisely `∅`,
`{AlexandroffChain.mk 1 1}`, and `Set.univ`. -/
theorem alexandroffChain_one_isOpen_iff (U : Set (AlexandroffChain 1)) :
    IsOpen U ↔ U = ∅ ∨ U = {AlexandroffChain.mk 1 1} ∨ U = univ := by
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  constructor
  · intro hU
    by_cases h0 : AlexandroffChain.mk 1 0 ∈ U
    · right; right
      ext x
      refine ⟨fun _ ↦ mem_univ x, fun _ ↦ hU (Fin.zero_le x.val) h0⟩
    · by_cases h1 : AlexandroffChain.mk 1 1 ∈ U
      · right; left
        ext x
        change x.val ∈ U ↔ x.val = (1 : Fin 2)
        fin_cases x
        · exact iff_of_false h0 (by decide)
        · exact iff_of_true h1 (by decide)
      · left
        ext x
        change x.val ∈ U ↔ False
        fin_cases x
        · exact iff_of_false h0 not_false
        · exact iff_of_false h1 not_false
  · rintro (rfl | rfl | rfl)
    · exact isUpperSet_empty
    · intro a b hab ha
      obtain rfl : a = AlexandroffChain.mk 1 1 := ha
      change b.val = (1 : Fin 2)
      have hle : (1 : Fin 2) ≤ b.val := hab
      fin_cases b
      · exact absurd hle (by decide)
      · rfl
    · exact isUpperSet_univ

/-- In `AlexandroffChain 1`, the open singleton `{mk 1 1}` has Krull dimension `0`. -/
theorem sierpinski_open_singleton_topologicalKrullDim :
    topologicalKrullDim ↥({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1)) = 0 := by
  have : Unique ↥({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1)) :=
    Set.uniqueSingleton (AlexandroffChain.mk 1 1)
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) topologicalKrullDim_nonneg

/-- In `AlexandroffChain 1`, the closed complement `{mk 1 1}ᶜ` has Krull dimension `0`. -/
theorem sierpinski_compl_singleton_topologicalKrullDim :
    topologicalKrullDim ↥(({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1))ᶜ) = 0 := by
  have : Subsingleton ↥(({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1))ᶜ) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
      rcases a with ⟨_ | _ | _, haLt⟩
      · rcases b with ⟨_ | _ | _, hbLt⟩
        · rfl
        · exact absurd rfl hb
        · omega
      · exact absurd rfl ha
      · omega)⟩
  have : Nonempty ↥(({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1))ᶜ) :=
    ⟨⟨AlexandroffChain.mk 1 0, by change (0 : Fin 2) ≠ (1 : Fin 2); decide⟩⟩
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) topologicalKrullDim_nonneg

/-- Sharpness witness for open-closed excision: on the Sierpiński space `AlexandroffChain 1`,
`max (dim {1}) (dim {1}ᶜ) = 0 < 1 = dim (AlexandroffChain 1)`. -/
theorem sierpinski_excision_gap :
    max (topologicalKrullDim ↥({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1)))
        (topologicalKrullDim ↥(({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1))ᶜ)) <
      topologicalKrullDim (AlexandroffChain 1) := by
  rw [sierpinski_open_singleton_topologicalKrullDim, sierpinski_compl_singleton_topologicalKrullDim,
    topologicalKrullDim_alexandroffChain 1]
  decide

/-- The Sierpiński space `AlexandroffChain 1` is a `[Nontrivial]` negative witness for
`HasOpenFullKrullDim`. -/
theorem not_hasOpenFullKrullDim_alexandroffChain_one :
    ¬ HasOpenFullKrullDim (AlexandroffChain 1) := by
  intro hfull
  have hU : IsOpen ({AlexandroffChain.mk 1 1} : Set (AlexandroffChain 1)) :=
    (alexandroffChain_one_isOpen_iff _).mpr (Or.inr (Or.inl rfl))
  have heq := topologicalKrullDim_eq_max_of_isOpen hfull hU
  exact sierpinski_excision_gap.ne' heq

/-- Concrete `[Nontrivial]` positive witness for `HasOpenFullKrullDim`: the discrete space `ℤ`. -/
theorem hasOpenFullKrullDim_int : HasOpenFullKrullDim ℤ :=
  HasOpenFullKrullDim.of_t2Space

/-- Concrete `[Nontrivial]` positive witness for `TauCeti.IsPureDimensional`: the discrete space `ℤ`
is pure-dimensional of dimension `0`. -/
theorem isPureDimensional_zero_int : TauCeti.IsPureDimensional 0 ℤ :=
  TauCeti.isPureDimensional_zero_of_discreteTopology ℤ

end
