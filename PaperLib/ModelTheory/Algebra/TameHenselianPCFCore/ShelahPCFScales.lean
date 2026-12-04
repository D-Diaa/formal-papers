module

public import PaperLib.SetTheory.Pcf.Generators

/-!
# Shelah's PCF Scales Modulo the Fréchet Filter and Product Cofinalities Under SSH

This module proves the existence of scales of length $\tau^+$ modulo the Fréchet filter
(`Filter.atTop`) and the resulting product-cofinality evaluations for strictly increasing
$\mathbb{N}$-sequences of regular cardinals under Shelah's Strong Hypothesis (`SSH`) and
under the Generalized Continuum Hypothesis (`GCH`), using standard Lean axioms:

1. **Nonprincipal maximal ideals under `SSH`**: for any strictly increasing sequence
   $a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals with supremum $\tau = \bigsqcup_n a_n$,
   every nonprincipal maximal ideal $D$ on $\mathbb{N}$ realizes
   $\mathrm{tcf}(\prod_n a_n / D) = \tau^+$
   (`Cardinal.isTrueCofinality_succ_of_ssh_of_nonprincipal`).
2. **Fréchet-filter scales under `SSH`**: whenever $2^{2^{\aleph_0}} \le \tau$ and `SSH` holds,
   transfinite recursion diagonalizing over all nonprincipal maximal ideals yields a scale of
   length $\tau^+$ modulo `Filter.atTop`
   (`Cardinal.exists_atTop_scale_succ_of_ssh_of_two_pow_two_pow_le`), realizing
   $\mathrm{tcf}(\prod_n a_n / J_{\mathrm{fin}}) = \tau^+$
   (`Cardinal.isTrueCofinality_atTop_succ_of_ssh_of_two_pow_two_pow_le`,
   `Cardinal.isTrueCofinality_pcfIdeal_succ_of_ssh_of_two_pow_two_pow_le`) and
   $\mathrm{cof}(\prod_n a_n) = \tau^+$
   (`Cardinal.cof_pi_eq_succ_of_ssh_of_two_pow_two_pow_le`).
3. **Specialization to $\prod_n \aleph_{n+1}$ and GCH witnesses**:
   $\mathrm{cof}(\prod_n \aleph_{n+1}) = \aleph_\omega^+$ under `SSH` with
   $2^{2^{\aleph_0}} \le \aleph_\omega$
   (`Cardinal.cof_pi_aleph_nat_succ_of_ssh_of_two_pow_two_pow_le`), concrete unconditional
   evaluations under `GCH` (`Cardinal.cof_pi_aleph_nat_succ_of_gch`,
   `Cardinal.cof_countableSubsetPoset_aleph_omega_of_gch`), and the unconditional lower bound
   $\tau^+ \le \mathrm{cof}(\prod_n a_n)$ (`Cardinal.succ_iSup_le_cof_pi_of_strictMono`,
   `Cardinal.cof_pi_aleph_nat_succ_ne_aleph_omega`).
-/

open scoped Cardinal Ordinal

universe u

open Cardinal

namespace PaperLib.Cardinal

public section

/-! ### Section 1: Nonprincipal maximal ideals and unconditional product cofinality lower bound -/

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (isSuccLimit_ord hκ).isSuccPrelimit

private lemma lt_iSup_of_strictMono {a : ℕ → Cardinal.{u}} (hmono : StrictMono a) (n : ℕ) :
    a n < ⨆ k, a k :=
  (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup Cardinal.bddAbove_of_small (n + 1))

private lemma not_isTrueCofinality_entry_of_finite_mem {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    {D : Order.Ideal (Set ℕ)} (hfin : ∀ s : Set ℕ, s.Finite → s ∈ D) {m : ℕ}
    (htcf : IsTrueCofinality D (fun n ↦ (a n).ord.ToType) (a m)) : False := by
  classical
  obtain ⟨hD, _, f, _, hf_cof⟩ := htcf
  have hbound : ∀ n : ℕ, m < n →
      ∃ u : (a n).ord.ToType, ∀ x : (a m).ord.ToType, f x n < u := fun n hmn ↦ by
    let s : Set (a n).ord.ToType := Set.range fun x : (a m).ord.ToType ↦ f x n
    have hnc : ¬ IsCofinal s := fun hcof ↦ by
      have hle := Order.cof_le hcof
      rw [Ordinal.cof_toType, (hreg n).cof_ord] at hle
      exact (hmono hmn).not_ge (hle.trans (Cardinal.mk_range_le.trans_eq (mk_ord_toType (a m))))
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨u, hu⟩ := hnc
    exact ⟨u, fun x ↦ lt_of_not_ge fun hle ↦ hu ⟨f x n, Set.mem_range_self x, hle⟩⟩
  let g : ∀ n, (a n).ord.ToType := fun n ↦
    if h : m < n then Classical.choose (hbound n h)
    else Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩
  have hlt : ∀ x : (a m).ord.ToType, D.IdealLt (f x) g := fun x ↦ by
    refine D.lower (fun n hn ↦ ?_) (hfin _ (Set.finite_lt_nat (m + 1)))
    by_contra hge
    have hmn : m < n := Nat.lt_of_succ_le (not_lt.mp hge)
    have hgx : f x n < g n := by
      simp only [g, hmn, ↓reduceDIte]
      exact Classical.choose_spec (hbound n hmn) x
    exact hn hgx
  obtain ⟨x₀, hx₀⟩ := hf_cof g
  exact (hlt x₀).asymm hD hx₀

private lemma cof_ord_iSup_le_aleph0 {a : ℕ → Cardinal.{u}} (hmono : StrictMono a) :
    (⨆ n, a n).ord.cof ≤ ℵ₀ := by
  let τ : Cardinal.{u} := ⨆ n, a n
  let x : ℕ → τ.ord.ToType := fun k ↦
    Ordinal.enum LT.lt ⟨(a k).ord, by
      rw [Ordinal.type_toType]; exact ord_lt_ord.mpr (lt_iSup_of_strictMono hmono k)⟩
  have hx_typein : ∀ k, Ordinal.typein LT.lt (x k) = (a k).ord := fun k ↦
    Ordinal.typein_enum LT.lt _
  have hcof_range : IsCofinal (Set.range x) := fun α ↦ by
    have hα_lt : #(Set.Iio α) < τ :=
      (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType τ)
    have hexk : ∃ k : ℕ, #(Set.Iio α) < a k := by
      by_contra hno; push Not at hno; exact hα_lt.not_ge (ciSup_le' hno)
    obtain ⟨k, hk⟩ := hexk
    refine ⟨x k, Set.mem_range_self k, le_of_lt ?_⟩
    rw [← Ordinal.typein_lt_typein LT.lt, hx_typein, Cardinal.lt_ord]
    have hcard := Ordinal.card_typein (r := (LT.lt : τ.ord.ToType → τ.ord.ToType → Prop)) α
    change (Ordinal.typein LT.lt α).card = #(Set.Iio α) at hcard
    exact hcard.trans_lt hk
  have hle := Order.cof_le hcof_range
  rw [Ordinal.cof_toType] at hle
  have hrange : #(Set.range x) ≤ (ℵ₀ : Cardinal.{u}) := by
    simpa only [Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0] using
      Cardinal.mk_range_le_lift (f := x)
  exact hle.trans hrange

private lemma iSup_lt_of_nonprincipal_isTrueCofinality {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    {D : Order.Ideal (Set ℕ)} (hfin : ∀ s : Set ℕ, s.Finite → s ∈ D)
    {κ : Cardinal.{u}} (htcf : IsTrueCofinality D (fun n ↦ (a n).ord.ToType) κ) :
    (⨆ n, a n) < κ := by
  classical
  let τ : Cardinal.{u} := ⨆ n, a n
  by_contra! hκ_le
  have hτ_gt : ℵ₀ < τ := (hreg 0).aleph0_le.trans_lt (lt_iSup_of_strictMono hmono 0)
  have hτ_cof_le : τ.ord.cof ≤ ℵ₀ := cof_ord_iSup_le_aleph0 hmono
  have hκ_lt : κ < τ := hκ_le.lt_of_ne fun heq ↦ by
    have hτ_reg : (⨆ n, a n).IsRegular := heq ▸ htcf.isRegular
    exact hτ_gt.not_ge (by rw [show τ = ⨆ n, a n from rfl, ← hτ_reg.cof_ord]; exact hτ_cof_le)
  have hexN : ∃ N : ℕ, κ < a N := by
    by_contra hno; push Not at hno; exact hκ_lt.not_ge (ciSup_le' hno)
  obtain ⟨N, hN⟩ := hexN
  obtain ⟨hD, _, f, _, hf_cof⟩ := htcf
  have hbound : ∀ n : ℕ, N ≤ n →
      ∃ u : (a n).ord.ToType, ∀ x : κ.ord.ToType, f x n < u := fun n hNn ↦ by
    let s : Set (a n).ord.ToType := Set.range fun x : κ.ord.ToType ↦ f x n
    have hnc : ¬ IsCofinal s := fun hcof ↦ by
      have hle := Order.cof_le hcof
      rw [Ordinal.cof_toType, (hreg n).cof_ord] at hle
      exact (hN.trans_le (hmono.monotone hNn)).not_ge
        (hle.trans (Cardinal.mk_range_le.trans_eq (mk_ord_toType κ)))
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨u, hu⟩ := hnc
    exact ⟨u, fun x ↦ lt_of_not_ge fun hle ↦ hu ⟨f x n, Set.mem_range_self x, hle⟩⟩
  let g : ∀ n, (a n).ord.ToType := fun n ↦
    if h : N ≤ n then Classical.choose (hbound n h)
    else Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩
  have hlt : ∀ x : κ.ord.ToType, D.IdealLt (f x) g := fun x ↦ by
    refine D.lower (fun n hn ↦ ?_) (hfin _ (Set.finite_lt_nat N))
    by_contra hge
    have hNn : N ≤ n := not_lt.mp hge
    have hgx : f x n < g n := by
      simp only [g, hNn, ↓reduceDIte]
      exact Classical.choose_spec (hbound n hNn) x
    exact hn hgx
  obtain ⟨x₀, hx₀⟩ := hf_cof g
  exact (hlt x₀).asymm hD hx₀

/-- Under `ShelahStrongHypothesis`, for any strictly increasing sequence $a : \mathbb{N} \to
\mathrm{Card}$ of regular cardinals with supremum $\tau = \bigsqcup_n a_n$, every nonprincipal
maximal ideal $D$ on $\mathbb{N}$ realizes $\mathrm{tcf}(\prod_n a_n / D) = \tau^+$. -/
theorem isTrueCofinality_succ_of_ssh_of_nonprincipal (hssh : ShelahStrongHypothesis.{u})
    {a : ℕ → Cardinal.{u}} (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    {D : Order.Ideal (Set ℕ)} (hD : D.IsMaximal) (hfin : ∀ s : Set ℕ, s.Finite → s ∈ D) :
    IsTrueCofinality D (fun n ↦ (a n).ord.ToType) (Order.succ (⨆ n, a n)) := by
  have _ : ∀ n, NoMaxOrder (a n).ord.ToType := fun n ↦ noMaxOrder_ord_toType (hreg n).aleph0_le
  have _ : ∀ n, Nonempty (a n).ord.ToType := fun n ↦
    ⟨Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩⟩
  obtain ⟨κ, hκ⟩ := exists_isTrueCofinality_of_isMaximal (α := fun n ↦ (a n).ord.ToType) hD
  have hmem : κ ∈ pcfSet a := ⟨D, hD, hκ⟩
  rw [pcfSet_eq_range_union_succ_of_ssh hssh hmono hreg] at hmem
  rcases hmem with ⟨m, rfl⟩ | rfl
  · exact False.elim (not_isTrueCofinality_entry_of_finite_mem hmono hreg hfin hκ)
  · exact hκ

/-- Unconditional lower bound: for any strictly increasing sequence $a : \mathbb{N} \to
\mathrm{Card}$ of regular cardinals, $(\bigsqcup_n a_n)^+ \le \mathrm{cof}(\prod_n a_n)$. -/
theorem succ_iSup_le_cof_pi_of_strictMono {a : ℕ → Cardinal.{u}} (hmono : StrictMono a)
    (hreg : ∀ n, (a n).IsRegular) :
    Order.succ (⨆ n, a n) ≤ Order.cof (∀ n : ℕ, (a n).ord.ToType) := by
  let Jfin : Order.Ideal (Set ℕ) :=
    { carrier := {s : Set ℕ | s.Finite}
      lower' := fun _ _ hst ht ↦ ht.subset hst
      nonempty' := ⟨∅, Set.finite_empty⟩
      directed' := fun s hs t ht ↦ ⟨s ∪ t, hs.union ht, Set.subset_union_left,
        Set.subset_union_right⟩ }
  have hJfin_proper : Jfin.IsProper :=
    Order.Ideal.isProper_iff_top_notMem.mpr (by rw [Set.top_eq_univ]; exact Set.infinite_univ)
  obtain ⟨D, hJD, hDmax⟩ := hJfin_proper.exists_le_maximal
  have _ : ∀ n, NoMaxOrder (a n).ord.ToType := fun n ↦ noMaxOrder_ord_toType (hreg n).aleph0_le
  have _ : ∀ n, Nonempty (a n).ord.ToType := fun n ↦
    ⟨Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩⟩
  obtain ⟨κ, hκ⟩ := exists_isTrueCofinality_of_isMaximal (α := fun n ↦ (a n).ord.ToType) hDmax
  have hlt : (⨆ n, a n) < κ :=
    iSup_lt_of_nonprincipal_isTrueCofinality hmono hreg (fun s hs ↦ hJD hs) hκ
  exact (Order.succ_le_of_lt hlt).trans (le_cof_pi_of_isTrueCofinality hκ)

/-! ### Section 2: Existence of scales modulo `Filter.atTop` under SSH -/

/-- Under `ShelahStrongHypothesis`, for any strictly increasing sequence $a : \mathbb{N} \to
\mathrm{Card}$ of regular cardinals whose supremum $\tau = \bigsqcup_n a_n$ satisfies
$2^{2^{\aleph_0}} \le \tau$, there exists a scale of length $\tau^+$ in $\prod_n a_n$ modulo
the Fréchet filter `Filter.atTop`. -/
theorem exists_atTop_scale_succ_of_ssh_of_two_pow_two_pow_le
    (hssh : ShelahStrongHypothesis.{u}) {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    (hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ ⨆ n, a n) :
    ∃ f : (Order.succ (⨆ n, a n)).ord.ToType → ∀ n : ℕ, (a n).ord.ToType,
      (∀ ⦃α β : (Order.succ (⨆ n, a n)).ord.ToType⦄, α < β →
        Ordinal.EventuallyLtMod Filter.atTop (f α) (f β)) ∧
      (∀ g : ∀ n : ℕ, (a n).ord.ToType,
        ∃ α : (Order.succ (⨆ n, a n)).ord.ToType,
          Ordinal.EventuallyLtMod Filter.atTop g (f α)) := by
  classical
  let τ : Cardinal.{u} := ⨆ n, a n
  have hτ_inf : ℵ₀ ≤ τ := (hreg 0).aleph0_le.trans (le_ciSup Cardinal.bddAbove_of_small 0)
  let NonprMax := {D : Order.Ideal (Set ℕ) // D.IsMaximal ∧ ∀ s : Set ℕ, s.Finite → s ∈ D}
  have hNonpr_card : #(ULift.{u} NonprMax) ≤ τ := by
    have hinj : Function.Injective (fun D : NonprMax ↦ (D.1 : Set (Set ℕ))) := fun _ _ h ↦
      Subtype.ext (SetLike.coe_injective h)
    have hcard0 : #NonprMax ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) := by
      calc #NonprMax ≤ #(Set (Set ℕ)) := Cardinal.mk_le_of_injective hinj
        _ = (2 : Cardinal.{0}) ^ #(Set ℕ) := Cardinal.mk_set
        _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ #ℕ) := by rw [Cardinal.mk_set]
        _ = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) := by rw [Cardinal.mk_nat]
    calc #(ULift.{u} NonprMax) = Cardinal.lift.{u} #NonprMax := Cardinal.mk_uLift _
      _ ≤ Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀)) :=
          Cardinal.lift_le.mpr hcard0
      _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
          simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
      _ ≤ τ := hle
  have htcf_all : ∀ D : NonprMax,
      ∃ f : (Order.succ τ).ord.ToType → ∀ n : ℕ, (a n).ord.ToType,
        (∀ ⦃α β : (Order.succ τ).ord.ToType⦄, α < β → D.1.IdealLt (f α) (f β)) ∧
        (∀ g : ∀ n : ℕ, (a n).ord.ToType,
          ∃ α : (Order.succ τ).ord.ToType, D.1.IdealLt g (f α)) := fun D ↦
    (isTrueCofinality_succ_of_ssh_of_nonprincipal hssh hmono hreg D.2.1 D.2.2).2.2
  choose fD hfD_inc hfD_cof using htcf_all
  have hIdx_card : ∀ α : (Order.succ τ).ord.ToType,
      #(Set.Iio α ⊕ ULift.{u} NonprMax) ≤ τ := fun α ↦ by
    have hIio : #(Set.Iio α) ≤ τ := Order.le_of_lt_succ
      ((Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType (Order.succ τ)))
    calc #(Set.Iio α ⊕ ULift.{u} NonprMax)
        = #(Set.Iio α) + #(ULift.{u} NonprMax) := by
          simp only [Cardinal.mk_sum, Cardinal.lift_id]
      _ ≤ τ + τ := add_le_add hIio hNonpr_card
      _ = τ := Cardinal.add_eq_self hτ_inf
  let step : ∀ α : (Order.succ τ).ord.ToType,
      (∀ β < α, ∀ n : ℕ, (a n).ord.ToType) → (∀ n : ℕ, (a n).ord.ToType) := fun α ih ↦
    let μ : Cardinal.{u} := #(Set.Iio α ⊕ ULift.{u} NonprMax)
    let e : μ.ord.ToType ≃ Set.Iio α ⊕ ULift.{u} NonprMax :=
      Classical.choice (Cardinal.eq.mp (mk_ord_toType μ))
    Classical.choose (exists_eventuallyLt_of_card_le hmono hreg (hIdx_card α) fun γ ↦
      Sum.elim (fun β : Set.Iio α ↦ ih β.1 β.2) (fun D : ULift.{u} NonprMax ↦ fD D.down α) (e γ))
  let h : (Order.succ τ).ord.ToType → ∀ n : ℕ, (a n).ord.ToType :=
    WellFounded.fix wellFounded_lt step
  have hh_spec : ∀ α : (Order.succ τ).ord.ToType,
      (∀ β < α, Ordinal.EventuallyLtMod Filter.atTop (h β) (h α)) ∧
      (∀ D : NonprMax, Ordinal.EventuallyLtMod Filter.atTop (fD D α) (h α)) := fun α ↦ by
    have hfix : h α = step α (fun β _ ↦ h β) := WellFounded.fix_eq wellFounded_lt step α
    let μ : Cardinal.{u} := #(Set.Iio α ⊕ ULift.{u} NonprMax)
    let e : μ.ord.ToType ≃ Set.Iio α ⊕ ULift.{u} NonprMax :=
      Classical.choice (Cardinal.eq.mp (mk_ord_toType μ))
    have hspec := Classical.choose_spec (exists_eventuallyLt_of_card_le hmono hreg (hIdx_card α)
      fun γ ↦ Sum.elim (fun β : Set.Iio α ↦ h β.1)
        (fun D : ULift.{u} NonprMax ↦ fD D.down α) (e γ))
    refine ⟨fun β hβα ↦ ?_, fun D ↦ ?_⟩
    · rw [Ordinal.eventuallyLtMod_iff, hfix]
      simpa only [step, Equiv.apply_symm_apply, Sum.elim_inl] using
        hspec (e.symm (Sum.inl ⟨β, hβα⟩))
    · rw [Ordinal.eventuallyLtMod_iff, hfix]
      simpa only [step, Equiv.apply_symm_apply, Sum.elim_inr] using
        hspec (e.symm (Sum.inr (ULift.up D)))
  refine ⟨h, fun α β hαβ ↦ (hh_spec β).1 α hαβ, fun g ↦ ?_⟩
  by_contra hnocof
  push Not at hnocof
  let s : (Order.succ τ).ord.ToType → Set ℕ := fun α ↦ {n : ℕ | h α n ≤ g n}
  have hs_inf : ∀ α : (Order.succ τ).ord.ToType, (s α).Infinite := fun α hfin ↦ by
    let N : ℕ := hfin.toFinset.sup id + 1
    apply hnocof α
    rw [Ordinal.eventuallyLtMod_iff, Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ lt_of_not_ge fun hle' ↦ ?_⟩
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hle'
    have hle_sup : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  have hs_sdiff_fin : ∀ {α β : (Order.succ τ).ord.ToType}, α ≤ β → (s β \ s α).Finite :=
    fun {α β} hαβ ↦ by
      rcases hαβ.eq_or_lt with rfl | hlt
      · simp
      · obtain ⟨N, hN⟩ :=
          Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp ((hh_spec β).1 α hlt))
        refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
        by_contra hge
        have hlt_n : h α n < h β n := hN n (not_lt.mp hge)
        exact hn.2 (hlt_n.le.trans hn.1)
  let α₀ : (Order.succ τ).ord.ToType :=
    Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr ((zero_le : 0 ≤ τ).trans_lt (Order.lt_succ τ))⟩
  let J : Order.Ideal (Set ℕ) :=
    { carrier := {t : Set ℕ | ∃ α : (Order.succ τ).ord.ToType, (t ∩ s α).Finite}
      lower' := fun _ _ hsub ⟨α, hα⟩ ↦ ⟨α, hα.subset (Set.inter_subset_inter_left (s α) hsub)⟩
      nonempty' := ⟨∅, α₀, by simp⟩
      directed' := fun t₁ ⟨α, hα⟩ t₂ ⟨β, hβ⟩ ↦ by
        refine ⟨t₁ ∪ t₂, ⟨max α β, ?_⟩, Set.subset_union_left, Set.subset_union_right⟩
        have hsub : (t₁ ∪ t₂) ∩ s (max α β) ⊆
            ((t₁ ∩ s α) ∪ (s (max α β) \ s α)) ∪ ((t₂ ∩ s β) ∪ (s (max α β) \ s β)) := by
          intro n ⟨ht, hsm⟩
          rcases ht with h1 | h2
          · by_cases ha : n ∈ s α
            · exact Or.inl (Or.inl ⟨h1, ha⟩)
            · exact Or.inl (Or.inr ⟨hsm, ha⟩)
          · by_cases hb : n ∈ s β
            · exact Or.inr (Or.inl ⟨h2, hb⟩)
            · exact Or.inr (Or.inr ⟨hsm, hb⟩)
        exact ((hα.union (hs_sdiff_fin (le_max_left α β))).union
          (hβ.union (hs_sdiff_fin (le_max_right α β)))).subset hsub }
  have hJ_proper : J.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    rintro ⟨α, hα⟩
    exact hs_inf α (by simpa only [Set.top_eq_univ, Set.univ_inter] using hα)
  obtain ⟨D, hJD, hDmax⟩ := hJ_proper.exists_le_maximal
  have hDfin : ∀ t : Set ℕ, t.Finite → t ∈ D := fun t ht ↦
    hJD ⟨α₀, ht.subset Set.inter_subset_left⟩
  let D' : NonprMax := ⟨D, hDmax, hDfin⟩
  obtain ⟨α, hα⟩ := hfD_cof D' g
  have hdom : D.IdealLt (fD D' α) (h α) := by
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp ((hh_spec α).2 D'))
    refine hDfin _ ((Set.finite_lt_nat N).subset fun n hn ↦ ?_)
    by_contra hge
    exact hn (hN n (not_lt.mp hge))
  have hgh : D.IdealLt g (h α) := hα.trans hdom
  have hsD : s α ∈ D := by
    refine D.lower (fun n hn ↦ ?_) hgh
    exact not_lt.mpr hn
  have hcomplD : (s α)ᶜ ∈ D := hJD ⟨α, by simp⟩
  have huniv : (⊤ : Set ℕ) ∈ D := by
    rw [Set.top_eq_univ, ← Set.union_compl_self (s α)]
    exact D.sup_mem hsD hcomplD
  exact hDmax.toIsProper.top_notMem huniv

/-- Under `ShelahStrongHypothesis`, for any strictly increasing sequence $a : \mathbb{N} \to
\mathrm{Card}$ of regular cardinals with $2^{2^{\aleph_0}} \le \tau = \bigsqcup_n a_n$, the true
cofinality of $\prod_n a_n$ modulo any ideal $J$ consisting of the finite subsets of $\mathbb{N}$
is $\tau^+$. -/
theorem isTrueCofinality_atTop_succ_of_ssh_of_two_pow_two_pow_le
    (hssh : ShelahStrongHypothesis.{u}) {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    (hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ ⨆ n, a n)
    {J : Order.Ideal (Set ℕ)} (hJ : ∀ s : Set ℕ, s ∈ J ↔ s.Finite) :
    IsTrueCofinality J (fun n ↦ (a n).ord.ToType) (Order.succ (⨆ n, a n)) := by
  have hτ_inf : ℵ₀ ≤ ⨆ n, a n := (hreg 0).aleph0_le.trans (le_ciSup Cardinal.bddAbove_of_small 0)
  obtain ⟨f, hf_inc, hf_cof⟩ :=
    exists_atTop_scale_succ_of_ssh_of_two_pow_two_pow_le hssh hmono hreg hle
  refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr
      (by rw [hJ, Set.top_eq_univ]; exact Set.infinite_univ),
    Cardinal.isRegular_succ hτ_inf, f, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp (hf_inc hαβ))
    rw [Order.Ideal.idealLt_iff, hJ]
    exact (Set.finite_lt_nat N).subset fun n hn ↦ by
      by_contra hge; exact hn (hN n (not_lt.mp hge))
  · obtain ⟨α, hα⟩ := hf_cof g
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp hα)
    refine ⟨α, ?_⟩
    rw [Order.Ideal.idealLt_iff, hJ]
    exact (Set.finite_lt_nat N).subset fun n hn ↦ by
      by_contra hge; exact hn (hN n (not_lt.mp hge))

/-- Specialization of `isTrueCofinality_atTop_succ_of_ssh_of_two_pow_two_pow_le` to the canonical
PCF ideal $J_{<\tau^+}[a]$. -/
theorem isTrueCofinality_pcfIdeal_succ_of_ssh_of_two_pow_two_pow_le
    (hssh : ShelahStrongHypothesis.{u}) {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    (hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ ⨆ n, a n) :
    IsTrueCofinality (pcfIdeal a (Order.succ (⨆ n, a n)))
      (fun n ↦ (a n).ord.ToType) (Order.succ (⨆ n, a n)) :=
  isTrueCofinality_atTop_succ_of_ssh_of_two_pow_two_pow_le hssh hmono hreg hle
    fun _ ↦ mem_pcfIdeal_succ_iff_finite_of_strictMono hmono hreg

/-! ### Section 3: Product cofinalities under SSH and concrete GCH witnesses -/

/-- Under `ShelahStrongHypothesis`, for any strictly increasing sequence $a : \mathbb{N} \to
\mathrm{Card}$ of regular cardinals with $2^{2^{\aleph_0}} \le \bigsqcup_n a_n$, the cofinality
of the product $\prod_n a_n$ equals $(\bigsqcup_n a_n)^+$. -/
theorem cof_pi_eq_succ_of_ssh_of_two_pow_two_pow_le
    (hssh : ShelahStrongHypothesis.{u}) {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular)
    (hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ ⨆ n, a n) :
    Order.cof (∀ n : ℕ, (a n).ord.ToType) = Order.succ (⨆ n, a n) := by
  have hτ_inf : ℵ₀ ≤ ⨆ n, a n := (hreg 0).aleph0_le.trans (le_ciSup Cardinal.bddAbove_of_small 0)
  obtain ⟨f, hf_inc, hf_cof⟩ :=
    exists_atTop_scale_succ_of_ssh_of_two_pow_two_pow_le hssh hmono hreg hle
  exact cof_pi_eq_of_atTop_scale (Cardinal.isRegular_succ hτ_inf)
    (fun n ↦ (le_ciSup Cardinal.bddAbove_of_small n).trans_lt (Order.lt_succ _)) f hf_inc hf_cof

private lemma strictMono_aleph_nat_succ :
    StrictMono (fun n : ℕ ↦ Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})) := fun _ _ hjk ↦
  Cardinal.aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.add_lt_add_right hjk 1))

private lemma isRegular_aleph_nat_succ (n : ℕ) :
    (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).IsRegular := by
  rw [Nat.cast_add, Nat.cast_one]
  exact Cardinal.isRegular_aleph_add_one (n : Ordinal.{u})

private lemma iSup_aleph_nat_succ :
    (⨆ n : ℕ, Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})) =
      Cardinal.aleph (ω : Ordinal.{u}) := by
  refine le_antisymm (ciSup_le' fun k ↦ Cardinal.aleph_le_aleph.mpr
    (Ordinal.natCast_lt_omega0 (k + 1)).le) ?_
  by_contra! hlt
  have hinf : ℵ₀ ≤ ⨆ k : ℕ, Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u}) :=
    (Cardinal.aleph0_le_aleph _).trans (le_ciSup Cardinal.bddAbove_of_small 0)
  obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr hinf
  have ho_lt : o < ω := Cardinal.aleph_lt_aleph.mp (ho.symm ▸ hlt)
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ho_lt
  have hle : Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u}) ≤ Cardinal.aleph (k : Ordinal.{u}) :=
    ho.symm ▸ le_ciSup Cardinal.bddAbove_of_small k
  exact (Cardinal.aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))).not_ge hle

/-- Under `ShelahStrongHypothesis`, if $2^{2^{\aleph_0}} \le \aleph_\omega$, then
$\mathrm{cof}(\prod_{n \in \mathbb{N}} \aleph_{n+1}) = \aleph_\omega^+$. -/
theorem cof_pi_aleph_nat_succ_of_ssh_of_two_pow_two_pow_le
    (hssh : ShelahStrongHypothesis.{u})
    (hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      Cardinal.aleph (ω : Ordinal.{u})) :
    Order.cof (∀ n : ℕ, (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) =
      Order.succ (Cardinal.aleph (ω : Ordinal.{u})) := by
  rw [← iSup_aleph_nat_succ.{u}]
  exact cof_pi_eq_succ_of_ssh_of_two_pow_two_pow_le hssh strictMono_aleph_nat_succ
    isRegular_aleph_nat_succ (iSup_aleph_nat_succ.{u}.symm ▸ hle)

/-- Concrete positive witness under `GCH`: assuming the Generalized Continuum Hypothesis,
$\mathrm{cof}(\prod_{n \in \mathbb{N}} \aleph_{n+1}) = \aleph_\omega^+$. -/
theorem cof_pi_aleph_nat_succ_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν) :
    Order.cof (∀ n : ℕ, (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) =
      Order.succ (Cardinal.aleph (ω : Ordinal.{u})) := by
  have h2_0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁ := by
    rw [hgch ℵ₀ le_rfl, Cardinal.succ_aleph0]
  have hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      Cardinal.aleph (ω : Ordinal.{u}) := by
    rw [h2_0, hgch ℵ₁ (Cardinal.aleph0_le_aleph _)]
    exact Order.succ_le_of_lt (Cardinal.aleph_lt_aleph.mpr (by simp))
  exact cof_pi_aleph_nat_succ_of_ssh_of_two_pow_two_pow_le
    (shelahStrongHypothesis_of_gch hgch) hle

/-- Concrete positive witness under `GCH`: assuming the Generalized Continuum Hypothesis,
$\mathrm{cof}([\aleph_\omega]^{\le \omega}) = \aleph_\omega^+$. -/
theorem cof_countableSubsetPoset_aleph_omega_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν) :
    Order.cof
        (PaperLib.Order.CountableSubsetPoset (Cardinal.aleph (ω : Ordinal.{u})).ord.ToType) =
      Order.succ (Cardinal.aleph (ω : Ordinal.{u})) := by
  have hτ_gt : (ℵ₀ : Cardinal.{u}) < Cardinal.aleph (ω : Ordinal.{u}) :=
    Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  have hcof_le : (Cardinal.aleph (ω : Ordinal.{u})).ord.cof ≤ ℵ₀ := by
    rw [← iSup_aleph_nat_succ.{u}]
    exact cof_ord_iSup_le_aleph0 strictMono_aleph_nat_succ
  rw [cof_countableSubsetPoset_of_gch_unconditional hgch hτ_gt,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hcof_le.not_gt h)]

/-- Unconditional sharpness witness: $\mathrm{cof}(\prod_{n \in \mathbb{N}} \aleph_{n+1}) \ne
\aleph_\omega$ under standard Lean axioms. -/
theorem cof_pi_aleph_nat_succ_ne_aleph_omega :
    Order.cof (∀ n : ℕ, (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) ≠
      Cardinal.aleph (ω : Ordinal.{u}) := by
  have hle : Order.succ (Cardinal.aleph (ω : Ordinal.{u})) ≤
      Order.cof (∀ n : ℕ, (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u})).ord.ToType) := by
    rw [← iSup_aleph_nat_succ.{u}]
    exact succ_iSup_le_cof_pi_of_strictMono strictMono_aleph_nat_succ isRegular_aleph_nat_succ
  exact ne_of_gt ((Order.lt_succ (Cardinal.aleph (ω : Ordinal.{u}))).trans_le hle)

end

end PaperLib.Cardinal
