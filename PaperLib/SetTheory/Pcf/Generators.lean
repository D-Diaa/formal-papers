module

public import PaperLib.SetTheory.Cardinal.PseudoPower
public import PaperLib.SetTheory.Cardinal.WeakPower
public import PaperLib.SetTheory.Pcf.Scales
public import Mathlib.Order.Cofinal
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# PCF Spectra, Ideals, Generators, Upper Bounds Modulo Ideals, and Covering Bounds

This module develops core PCF-theoretic infrastructure in `Cardinal` using standard Lean axioms:

1. **PCF spectrum and ideals**: `Cardinal.pcfSet` ($\mathrm{pcf}(a)$), subset spectrum
   `Cardinal.pcfOn` ($\mathrm{pcf}_s(a)$), the PCF ideal `Cardinal.pcfIdeal` ($J_{<\lambda}[a]$),
   and PCF generators `Cardinal.IsPCFGenerator`, together with existence of true cofinalities
   modulo maximal ideals and principal-ideal membership.
2. **Upper bounds modulo ideals**: `Cardinal.IsUpperBoundMod`, `Cardinal.IsLeastUpperBoundMod`,
   and `Cardinal.IsExactUpperBoundMod`, equivalence of least upper bounds with minimal upper
   bounds, exact-implies-least, characterization of top exact upper bounds as scales, and
   existence of least upper bounds modulo $(\max(\aleph_0, |I|))^+$-complete ideals.
3. **Cofinal $\mathbb{N}$-sequences and SSH spectra**: pointwise domination modulo the Fréchet
   filter, existence of strictly $<_{\mathrm{atTop}}$-increasing sequences of length $\tau^+$,
   characterization of $J_{<\tau^+}[a]$ as the finite ideal, and the SSH identification
   $\mathrm{pcf}(a) = \mathrm{range}(a) \cup \{\tau^+\}$.
4. **Generator decomposition and covering bounds**: universal lower bounds
   $\kappa \le \mathrm{cof}(\prod a)$ for $\kappa \in \mathrm{pcf}(a)$, the finite generator
   cofinality theorem $\mathrm{cof}(\prod a) = \max \mathrm{pcf}(a)$, and unconditional
   covering-number evaluations $\mathrm{cof}([\tau]^{\le \omega})$ under $\mathrm{SCH}$ and
   $\mathrm{GCH}$.
-/

open scoped Cardinal Ordinal

universe u v w

open Cardinal

namespace PaperLib.Cardinal

/-! ### Private helpers for principal maximal ideals and ultraproduct quotients -/

private def principalMaxIdeal {ι : Type v} (i : ι) : Order.Ideal (Set ι) where
  carrier := {s : Set ι | i ∉ s}
  lower' _ _ hst ht hi := ht (hst hi)
  nonempty' := ⟨∅, Set.notMem_empty i⟩
  directed' s hs t ht :=
    ⟨s ∪ t, fun h ↦ h.elim hs ht, Set.subset_union_left, Set.subset_union_right⟩

private lemma isMaximal_principalMaxIdeal {ι : Type v} (i : ι) :
    (principalMaxIdeal i).IsMaximal := by
  rw [Order.Ideal.isMaximal_iff]
  refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr fun h ↦ h (Set.mem_univ i), fun K hK ↦ ?_⟩
  ext s
  simp only [Set.mem_univ, iff_true]
  obtain ⟨t, htK, htD⟩ := IsConcreteLE.exists_of_lt hK
  have hit : i ∈ t := by by_contra hni; exact htD hni
  have hcompl : ({i}ᶜ : Set ι) ∈ K := hK.le fun h ↦ h rfl
  have huniv : (Set.univ : Set ι) = t ∪ {i}ᶜ := by
    ext j
    by_cases hji : j = i
    · subst hji; exact ⟨fun _ ↦ Or.inl hit, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ Or.inr hji, fun _ ↦ trivial⟩
  exact K.lower (Set.subset_univ s) (huniv ▸ K.sup_mem htK hcompl)

private lemma mem_or_compl_mem_of_isMaximal {ι : Type v} {D : Order.Ideal (Set ι)}
    (hD : D.IsMaximal) (s : Set ι) : s ∈ D ∨ sᶜ ∈ D := by
  by_cases hs : s ∈ D
  · exact Or.inl hs
  · refine Or.inr ?_
    have htop : ((D ⊔ Order.Ideal.principal s : Order.Ideal (Set ι)) : Set (Set ι)) = Set.univ :=
      hD.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem hs)
    have huniv : (Set.univ : Set ι) ∈ D ⊔ Order.Ideal.principal s := by
      rw [← SetLike.mem_coe, htop]; exact Set.mem_univ _
    rcases Order.Ideal.mem_sup.mp huniv with ⟨a, ha, b, hb, hsub⟩
    rw [Order.Ideal.mem_principal] at hb
    refine D.lower (fun i hi ↦ ?_) ha
    rcases hsub (Set.mem_univ i) with hia | hib
    · exact hia
    · exact False.elim (hi (hb hib))

private lemma eq_principalMaxIdeal_of_singleton_notMem {ι : Type v}
    {D : Order.Ideal (Set ι)} (hD : D.IsMaximal) {i : ι} (hi : ({i} : Set ι) ∉ D) :
    D = principalMaxIdeal i := by
  have hcompl : ({i}ᶜ : Set ι) ∈ D := (mem_or_compl_mem_of_isMaximal hD {i}).resolve_left hi
  ext s
  change s ∈ D ↔ i ∉ s
  refine ⟨fun hs his ↦ hi (D.lower (Set.singleton_subset_iff.mpr his) hs), fun hnis ↦ ?_⟩
  have hsub : s ⊆ ({i}ᶜ : Set ι) := fun j hj hjeq ↦ hnis (Set.mem_singleton_iff.mp hjeq ▸ hj)
  exact D.lower hsub hcompl

private lemma exists_singleton_notMem_of_finite_notMem {ι : Type v} {D : Order.Ideal (Set ι)}
    {s : Set ι} (hs : s.Finite) (hsD : s ∉ D) : ∃ i ∈ s, ({i} : Set ι) ∉ D := by
  by_contra hall
  push Not at hall
  have hmem : ∀ t : Set ι, t.Finite → t ⊆ s → t ∈ D := fun t ht ↦
    Set.Finite.induction_on t ht (fun _ ↦ D.bot_mem) fun {a u} _ _ ih hsub ↦ by
      have ha : ({a} : Set ι) ∈ D := hall a (hsub (Set.mem_insert a u))
      have hu : u ∈ D := ih (fun x hx ↦ hsub (Set.mem_insert_of_mem a hx))
      simpa only [Set.singleton_union] using D.sup_mem ha hu
  exact hsD (hmem s hs Set.Subset.rfl)

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (isSuccLimit_ord hκ).isSuccPrelimit

private lemma isTrueCofinality_lift {ι : Type*} {J : Order.Ideal (Set ι)}
    {α : ι → Type*} [∀ i, Preorder (α i)] {κ : Cardinal.{u}}
    (h : IsTrueCofinality J α κ) :
    IsTrueCofinality J α (Cardinal.lift.{v} κ) := by
  obtain ⟨hJ, hκ, f, hf_inc, hf_cof⟩ := h
  have htype : Ordinal.lift.{u, max v u}
      (Ordinal.type ((· < ·) : (Cardinal.lift.{v} κ).ord.ToType → _ → Prop)) =
      Ordinal.lift.{max v u, u} (Ordinal.type ((· < ·) : κ.ord.ToType → _ → Prop)) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, ← Cardinal.lift_ord, Ordinal.lift_lift]
  obtain ⟨e⟩ := Ordinal.lift_type_eq.mp htype
  have hreg : (Cardinal.lift.{v} κ).IsRegular :=
    ⟨Cardinal.lift_aleph0.{v, u} ▸ Cardinal.lift_le.mpr hκ.1, by
      rw [← Cardinal.lift_ord, ← Ordinal.lift_cof]; exact Cardinal.lift_le.mpr hκ.2⟩
  refine ⟨hJ, hreg, fun x ↦ f (e x), fun _ _ hxy ↦ hf_inc (e.map_rel_iff.mpr hxy), fun g ↦ ?_⟩
  obtain ⟨z, hz⟩ := hf_cof g
  exact ⟨e.symm z, by simpa only [RelIso.apply_symm_apply] using hz⟩

private lemma isTrueCofinality_principalMaxIdeal {ι : Type v} {a : ι → Cardinal.{u}}
    (hpos : ∀ j, 0 < a j) {i : ι} (hi : (a i).IsRegular) :
    IsTrueCofinality (principalMaxIdeal i) (fun j ↦ (a j).ord.ToType) (a i) := by
  classical
  refine ⟨(isMaximal_principalMaxIdeal i).toIsProper, hi, ?_⟩
  let f : (a i).ord.ToType → ∀ j, (a j).ord.ToType := fun x j ↦
    if h : j = i then h ▸ x else Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (hpos j)⟩
  refine ⟨f, fun x y hxy hmem ↦ hmem (by simpa only [f, ↓reduceDIte] using hxy), fun g ↦ ?_⟩
  have := noMaxOrder_ord_toType hi.aleph0_le
  obtain ⟨x, hx⟩ := exists_gt (g i)
  exact ⟨x, fun hmem ↦ hmem (by simpa only [f, ↓reduceDIte] using hx)⟩

private noncomputable def maxIdealRel {ι : Type v} {α : ι → Type u} [∀ i, LinearOrder (α i)]
    (D : Order.Ideal (Set ι)) : Setoid (∀ i, α i) where
  r f g := D.IdealLe f g ∧ D.IdealLe g f
  iseqv :=
    ⟨fun f ↦ ⟨D.idealLe_refl f, D.idealLe_refl f⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
     fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩⟩

private lemma exists_strictMono_cofinal_regular {Q : Type w}
    [LinearOrder Q] [Nonempty Q] [NoMaxOrder Q] :
    ∃ (κ : Cardinal.{w}) (q : κ.ord.ToType → Q),
      κ.IsRegular ∧ StrictMono q ∧ IsCofinal (Set.range q) := by
  let κ := Order.cof Q
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq Q
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans hScard.symm)
  have hex_ub : ∀ (x : κ.ord.ToType) (g : Set.Iio x → Q), ∃ u : Q, ∀ y : Set.Iio x, g y < u := by
    intro x g
    have hlt : #(Set.range g) < Order.cof Q := Cardinal.mk_range_le.trans_lt
      ((Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType κ))
    have hnc : ¬ IsCofinal (Set.range g) := fun hc ↦ hlt.not_ge (Order.cof_le hc)
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨u, hu⟩ := hnc
    exact ⟨u, fun y ↦ lt_of_not_ge fun hle ↦ hu ⟨g y, Set.mem_range_self y, hle⟩⟩
  let step : ∀ x : κ.ord.ToType, (∀ y < x, Q) → Q := fun x ih ↦
    Classical.choose (exists_gt (max (Classical.choose (hex_ub x fun y ↦ ih y.1 y.2)) (e x).1))
  let q : κ.ord.ToType → Q := WellFounded.fix wellFounded_lt step
  have hq_spec : ∀ x : κ.ord.ToType, (∀ y < x, q y < q x) ∧ (e x).1 < q x := fun x ↦ by
    have hfix : q x = step x (fun y _ ↦ q y) := WellFounded.fix_eq wellFounded_lt step x
    have hgt := Classical.choose_spec
      (exists_gt (max (Classical.choose (hex_ub x fun y ↦ q y.1)) (e x).1))
    rw [show Classical.choose
      (exists_gt (max (Classical.choose (hex_ub x fun y ↦ q y.1)) (e x).1)) = q x from
      hfix.symm] at hgt
    exact ⟨fun y hyx ↦ (Classical.choose_spec (hex_ub x fun z ↦ q z.1) ⟨y, hyx⟩).trans
      ((le_max_left _ _).trans_lt hgt), (le_max_right _ _).trans_lt hgt⟩
  have hq_mono : StrictMono q := fun _ _ h ↦ (hq_spec _).1 _ h
  have hq_cof : IsCofinal (Set.range q) := fun z ↦ by
    obtain ⟨s, hs, hzs⟩ := hScof z
    let x := e.symm ⟨s, hs⟩
    exact ⟨q x, Set.mem_range_self x, hzs.trans ((by simp [x] : (e x).1 = s) ▸ (hq_spec x).2.le)⟩
  have hκ_reg : κ.IsRegular := ⟨Order.aleph0_le_cof, by
    have hc := Order.cof_congr_of_strictMono hq_mono hq_cof
    rw [Ordinal.cof_toType] at hc; exact hc.ge⟩
  exact ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩

/-- Every product of nonempty linear orders without maximum elements admits a true cofinality
modulo any maximal ideal on the index type. -/
public theorem exists_isTrueCofinality_of_isMaximal {ι : Type v} {α : ι → Type u}
    [∀ i, LinearOrder (α i)] [∀ i, NoMaxOrder (α i)] [∀ i, Nonempty (α i)]
    {D : Order.Ideal (Set ι)} (hD : D.IsMaximal) :
    ∃ κ : Cardinal.{max v u}, IsTrueCofinality D α κ := by
  classical
  let rel := maxIdealRel (α := α) D
  let Q := Quotient rel
  let leQ : Q → Q → Prop := Quotient.lift₂ (fun x y ↦ D.IdealLe x y)
    fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ propext ⟨fun h ↦ h2.trans (h.trans h3),
      fun h ↦ h1.trans (h.trans h4)⟩
  let poQ : PartialOrder Q :=
    { le := leQ
      le_refl := fun q ↦ Quotient.inductionOn q fun f ↦ D.idealLe_refl f
      le_trans := fun q₁ q₂ q₃ ↦ Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h1 h2 ↦ h1.trans h2
      le_antisymm := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h1 h2 ↦
        Quotient.sound ⟨h1, h2⟩ }
  let linQ : LinearOrder Q :=
    { poQ with
      le_total := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun f g ↦
        (hD.idealLe_or_idealLt f g).elim Or.inl fun h ↦ Or.inr h.idealLe
      toDecidableLE := Classical.decRel _ }
  let hneQ : Nonempty Q := ⟨Quotient.mk rel (fun i ↦ Classical.arbitrary (α i))⟩
  let hnomaxQ : NoMaxOrder Q :=
    ⟨fun q ↦ Quotient.inductionOn q fun f ↦ by
      choose g hg using fun i ↦ exists_gt (f i)
      have hlt : D.IdealLt f g := D.idealLt_of_lt hg
      exact ⟨Quotient.mk rel g, hlt.idealLe, hlt.not_idealLe hD.toIsProper⟩⟩
  obtain ⟨κ, q, hκ_reg, hq_mono, hq_cof⟩ :=
    @exists_strictMono_cofinal_regular Q linQ hneQ hnomaxQ
  let f : κ.ord.ToType → ∀ i, α i := fun x ↦ Quotient.out (q x)
  have hf_inc : ∀ ⦃x y : κ.ord.ToType⦄, x < y → D.IdealLt (f x) (f y) := fun x y hxy ↦ by
    refine (hD.idealLe_or_idealLt (f y) (f x)).resolve_left fun hle ↦
      not_le_of_gt (hq_mono hxy) ?_
    change leQ (q y) (q x)
    rw [← Quotient.out_eq (q y), ← Quotient.out_eq (q x)]
    exact hle
  have hf_cof : ∀ g : ∀ i, α i, ∃ x : κ.ord.ToType, D.IdealLt g (f x) := fun g ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hzx⟩ := hq_cof (Quotient.mk rel g)
    have := noMaxOrder_ord_toType hκ_reg.aleph0_le
    obtain ⟨y, hxy⟩ := exists_gt x
    have hqy : @LT.lt Q linQ.toLT (Quotient.mk rel g) (q y) :=
      @lt_of_le_of_lt Q linQ.toPreorder _ _ _ hzx (hq_mono hxy)
    refine ⟨y, (hD.idealLe_or_idealLt (f y) g).resolve_left fun hle ↦ ?_⟩
    apply @not_le_of_gt Q linQ.toPreorder _ _ hqy
    change leQ (q y) (Quotient.mk rel g)
    rw [← Quotient.out_eq (q y)]
    exact hle
  exact ⟨κ, hD.toIsProper, hκ_reg, f, hf_inc, hf_cof⟩

/-! ### Section 1: PCF spectrum, ideals, and generators -/

/-- The PCF spectrum $\mathrm{pcf}(a)$ of a family of cardinals $a : \iota \to \mathrm{Card}$:
the set of cardinals in `Cardinal.{max v u}` realized as true cofinalities of
$\prod_{i \in \iota} a_i / D$ for maximal ideals $D$ on $\iota$. -/
@[expose] public def pcfSet {ι : Type v} (a : ι → Cardinal.{u}) : Set Cardinal.{max v u} :=
  {κ : Cardinal.{max v u} | ∃ D : Order.Ideal (Set ι),
    D.IsMaximal ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ}

/-- Definitional unfolding of `Cardinal.pcfSet`. -/
public theorem pcfSet_def {ι : Type v} (a : ι → Cardinal.{u}) :
    pcfSet a = {κ : Cardinal.{max v u} | ∃ D : Order.Ideal (Set ι),
      D.IsMaximal ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ} :=
  rfl

/-- Membership characterization for `Cardinal.pcfSet`. -/
@[grind =]
public theorem mem_pcfSet_iff {ι : Type v} {a : ι → Cardinal.{u}} {κ : Cardinal.{max v u}} :
    κ ∈ pcfSet a ↔ ∃ D : Order.Ideal (Set ι),
      D.IsMaximal ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ :=
  Iff.rfl

/-- Every element of $\mathrm{pcf}(a)$ is a regular cardinal. -/
public theorem IsRegular.of_mem_pcfSet {ι : Type v} {a : ι → Cardinal.{u}}
    {κ : Cardinal.{max v u}} (hκ : κ ∈ pcfSet a) : κ.IsRegular :=
  let ⟨_, _, htcf⟩ := hκ; htcf.isRegular

/-- Every regular entry $a_i$ of a family of positive cardinals belongs to $\mathrm{pcf}(a)$
(lifted into `Cardinal.{max v u}`), witnessed by the principal maximal ideal
$\{s \mid i \notin s\}$. -/
public theorem mem_pcfSet_of_isRegular {ι : Type v} {a : ι → Cardinal.{u}}
    (hpos : ∀ j, 0 < a j) {i : ι} (hi : (a i).IsRegular) :
    Cardinal.lift.{v} (a i) ∈ pcfSet a :=
  ⟨principalMaxIdeal i, isMaximal_principalMaxIdeal i,
    isTrueCofinality_lift (isTrueCofinality_principalMaxIdeal hpos hi)⟩

/-- The localized PCF spectrum $\mathrm{pcf}_s(a)$ on a subset $s \subseteq \iota$: true
cofinalities in `Cardinal.{max v u}` realized by maximal ideals $D$ with $s \notin D$. -/
@[expose] public def pcfOn {ι : Type v} (a : ι → Cardinal.{u}) (s : Set ι) :
    Set Cardinal.{max v u} :=
  {κ : Cardinal.{max v u} | ∃ D : Order.Ideal (Set ι),
    D.IsMaximal ∧ s ∉ D ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ}

/-- Definitional unfolding of `Cardinal.pcfOn`. -/
public theorem pcfOn_def {ι : Type v} (a : ι → Cardinal.{u}) (s : Set ι) :
    pcfOn a s = {κ : Cardinal.{max v u} | ∃ D : Order.Ideal (Set ι),
      D.IsMaximal ∧ s ∉ D ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ} :=
  rfl

/-- Membership characterization for `Cardinal.pcfOn`. -/
@[grind =]
public theorem mem_pcfOn_iff {ι : Type v} {a : ι → Cardinal.{u}} {s : Set ι}
    {κ : Cardinal.{max v u}} :
    κ ∈ pcfOn a s ↔ ∃ D : Order.Ideal (Set ι),
      D.IsMaximal ∧ s ∉ D ∧ IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ :=
  Iff.rfl

/-- Every maximal ideal $D$ missing $s$ on a family of infinite cardinals realizes a true
cofinality landing in `pcfOn a s` (across arbitrary universes `v` and `u`). -/
public theorem exists_mem_pcfOn_of_isMaximal {ι : Type v} {a : ι → Cardinal.{u}}
    (hinf : ∀ i, ℵ₀ ≤ a i) {D : Order.Ideal (Set ι)} (hD : D.IsMaximal)
    {s : Set ι} (hs : s ∉ D) :
    ∃ κ ∈ pcfOn a s, IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ := by
  have _ : ∀ i, NoMaxOrder (a i).ord.ToType := fun i ↦ noMaxOrder_ord_toType (hinf i)
  have _ : ∀ i, Nonempty (a i).ord.ToType := fun i ↦
    ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le (hinf i))⟩⟩
  obtain ⟨κ, hκ⟩ := exists_isTrueCofinality_of_isMaximal (α := fun i ↦ (a i).ord.ToType) hD
  exact ⟨κ, ⟨D, hD, hs, hκ⟩, hκ⟩

/-- The localized spectrum on $s$ is contained in $\mathrm{pcf}(a)$. -/
public theorem pcfOn_subset_pcfSet {ι : Type v} (a : ι → Cardinal.{u}) (s : Set ι) :
    pcfOn a s ⊆ pcfSet a :=
  fun _ ⟨D, hD, _, htcf⟩ ↦ ⟨D, hD, htcf⟩

/-- The localized spectrum on the universal set equals $\mathrm{pcf}(a)$. -/
@[simp, grind =]
public theorem pcfOn_univ {ι : Type v} (a : ι → Cardinal.{u}) :
    pcfOn a Set.univ = pcfSet a := by
  ext κ
  exact ⟨fun ⟨D, hD, _, h⟩ ↦ ⟨D, hD, h⟩,
    fun ⟨D, hD, h⟩ ↦ ⟨D, hD, hD.toIsProper.top_notMem, h⟩⟩

/-- For a constant family of regular cardinals $\kappa > \#\iota$, the constant functions form a
true cofinality witness of length $\kappa$ modulo every proper ideal. -/
public theorem isTrueCofinality_const_of_card_lt {ι : Type v} {J : Order.Ideal (Set ι)}
    (hJ : J.IsProper) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} κ) :
    IsTrueCofinality J (fun _ : ι ↦ κ.ord.ToType) κ := by
  refine ⟨hJ, hκ, fun x _ ↦ x, fun _ _ hxy ↦ J.idealLt_of_lt fun _ ↦ hxy, fun g ↦ ?_⟩
  have hnc : ¬ IsCofinal (Set.range g) := fun hcof ↦ by
    have hle : κ ≤ #(Set.range g) := by
      simpa only [Ordinal.cof_toType, hκ.cof_ord] using Order.cof_le hcof
    have hrange : Cardinal.lift.{v} #(Set.range g) ≤ Cardinal.lift.{u} #ι := by
      simpa only [Cardinal.lift_umax] using Cardinal.mk_range_le_lift (f := g)
    exact hι.not_ge ((Cardinal.lift_le.mpr hle).trans hrange)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨x, hx⟩ := hnc
  exact ⟨x, J.idealLt_of_lt fun i ↦ lt_of_not_ge fun hle ↦ hx ⟨g i, Set.mem_range_self i, hle⟩⟩

/-- For a nonempty index type $\iota$ and a regular cardinal $\kappa > \#\iota$, the PCF spectrum
of the constant family $\kappa$ is the singleton $\{\mathrm{lift}(\kappa)\}$. -/
public theorem pcfSet_const_of_card_lt {ι : Type v} [Nonempty ι] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} κ) :
    pcfSet (fun _ : ι ↦ κ) = {Cardinal.lift.{v} κ} := by
  ext μ
  simp only [mem_pcfSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨D, hD, htcf⟩ ↦
      htcf.eq (isTrueCofinality_lift (isTrueCofinality_const_of_card_lt hD.toIsProper hκ hι)),
    fun h ↦ h ▸ mem_pcfSet_of_isRegular (i := Classical.arbitrary ι) (fun _ ↦ hκ.pos) hκ⟩

/-- The PCF ideal $J_{<\lambda}[a]$ consisting of sets $s \subseteq \iota$ such that every
maximal ideal $D$ with $s \notin D$ has $\mathrm{tcf}(\prod a / D) < \lambda$. -/
@[expose] public def pcfIdeal {ι : Type v} (a : ι → Cardinal.{u}) (lam : Cardinal.{max v u}) :
    Order.Ideal (Set ι) where
  carrier := {s : Set ι | ∀ D : Order.Ideal (Set ι), D.IsMaximal → s ∉ D →
    ∀ κ : Cardinal.{max v u}, IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ → κ < lam}
  lower' _ _ hst ht D hD hs κ hκ := ht D hD (fun htD ↦ hs (D.lower hst htD)) κ hκ
  nonempty' := ⟨∅, fun D _ h ↦ False.elim (h D.bot_mem)⟩
  directed' s hs t ht := by
    refine ⟨s ∪ t, fun D hD hst κ hκ ↦ ?_, Set.subset_union_left, Set.subset_union_right⟩
    by_cases hsD : s ∈ D
    · exact ht D hD (fun htD ↦ hst (D.sup_mem hsD htD)) κ hκ
    · exact hs D hD hsD κ hκ

/-- Membership characterization for `Cardinal.pcfIdeal`. -/
@[grind =]
public theorem mem_pcfIdeal_iff {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} {s : Set ι} :
    s ∈ pcfIdeal a lam ↔ ∀ D : Order.Ideal (Set ι), D.IsMaximal → s ∉ D →
      ∀ κ : Cardinal.{max v u}, IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ → κ < lam :=
  Iff.rfl

/-- Membership in `Cardinal.pcfIdeal` expressed via the localized spectrum `Cardinal.pcfOn`. -/
public theorem mem_pcfIdeal_iff_forall_pcfOn_lt {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} {s : Set ι} :
    s ∈ pcfIdeal a lam ↔ ∀ κ ∈ pcfOn a s, κ < lam :=
  ⟨fun hs _ ⟨D, hD, hsD, hκ⟩ ↦ hs D hD hsD _ hκ,
   fun hs D hD hsD κ hκ ↦ hs κ ⟨D, hD, hsD, hκ⟩⟩

/-- Monotonicity of `Cardinal.pcfIdeal` in the threshold cardinal $\lambda$. -/
public theorem pcfIdeal_mono {ι : Type v} (a : ι → Cardinal.{u})
    {lam₁ lam₂ : Cardinal.{max v u}} (h : lam₁ ≤ lam₂) :
    pcfIdeal a lam₁ ≤ pcfIdeal a lam₂ :=
  fun _ hs D hD hsD κ hκ ↦ (hs D hD hsD κ hκ).trans_le h

/-- If $D$ is a maximal ideal realizing true cofinality $\kappa$, then $J_{<\kappa}[a] \le D$. -/
public theorem pcfIdeal_le_of_isMaximal {ι : Type v} {a : ι → Cardinal.{u}}
    {D : Order.Ideal (Set ι)} (hD : D.IsMaximal) {κ : Cardinal.{max v u}}
    (hκ : IsTrueCofinality D (fun i ↦ (a i).ord.ToType) κ) :
    pcfIdeal a κ ≤ D := fun s hs ↦ by
  by_contra hsD
  exact (hs D hD hsD κ hκ).false

/-- The universal set belongs to $J_{<\lambda}[a]$ iff every cardinal in $\mathrm{pcf}(a)$ is
strictly below $\lambda$. -/
public theorem univ_mem_pcfIdeal_iff {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} :
    Set.univ ∈ pcfIdeal a lam ↔ ∀ κ ∈ pcfSet a, κ < lam := by
  rw [mem_pcfIdeal_iff_forall_pcfOn_lt, pcfOn_univ]

/-- Every finite subset $s \subseteq \iota$ whose coordinates are regular and below $\lambda$
belongs to $J_{<\lambda}[a]$. -/
public theorem finite_mem_pcfIdeal_of_forall_lt {ι : Type v} {a : ι → Cardinal.{u}}
    (hpos : ∀ j, 0 < a j) {lam : Cardinal.{max v u}} {s : Set ι} (hs : s.Finite)
    (hreg : ∀ i ∈ s, (a i).IsRegular) (hlt : ∀ i ∈ s, Cardinal.lift.{v} (a i) < lam) :
    s ∈ pcfIdeal a lam := by
  intro D hD hsD κ hκ
  obtain ⟨i, his, hiD⟩ := exists_singleton_notMem_of_finite_notMem hs hsD
  have hDeq : D = principalMaxIdeal i := eq_principalMaxIdeal_of_singleton_notMem hD hiD
  subst hDeq
  exact (hκ.eq (isTrueCofinality_lift (isTrueCofinality_principalMaxIdeal hpos (hreg i his)))) ▸
    hlt i his

/-- For a constant regular family $\kappa$, $J_{<\lambda}$ is $\bot$ whenever
$\lambda \le \mathrm{lift}(\kappa)$. -/
public theorem pcfIdeal_const_eq_bot_of_le {ι : Type v} {κ : Cardinal.{u}}
    {lam : Cardinal.{max v u}} (hκ : κ.IsRegular) (hle : lam ≤ Cardinal.lift.{v} κ) :
    pcfIdeal (fun _ : ι ↦ κ) lam = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  have hemp : s = ∅ := by
    by_contra hne
    obtain ⟨i, his⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hlt := hs (principalMaxIdeal i) (isMaximal_principalMaxIdeal i)
      (show ¬ (i ∉ s) from not_not.mpr his) (Cardinal.lift.{v} κ)
      (isTrueCofinality_lift (isTrueCofinality_principalMaxIdeal (fun _ ↦ hκ.pos) hκ))
    exact (hlt.trans_le hle).false
  rw [hemp]
  exact (⊥ : Order.Ideal (Set ι)).bot_mem

/-- For a constant regular family $\kappa > \#\iota$, $J_{<\lambda}$ is $\top$ whenever
$\mathrm{lift}(\kappa) < \lambda$. -/
public theorem pcfIdeal_const_eq_top_of_lt {ι : Type v} {κ : Cardinal.{u}}
    {lam : Cardinal.{max v u}} (hκ : κ.IsRegular)
    (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} κ) (hlt : Cardinal.lift.{v} κ < lam) :
    pcfIdeal (fun _ : ι ↦ κ) lam = ⊤ := by
  rw [eq_top_iff]
  intro s _ D hD _ μ hμ
  exact (hμ.eq (isTrueCofinality_lift (isTrueCofinality_const_of_card_lt hD.toIsProper hκ hι))) ▸
    hlt

/-- A set $B \subseteq \iota$ is a PCF generator for $\lambda$ over $a$ if
$B \in J_{<\lambda^+}[a]$ and $s \setminus B \in J_{<\lambda}[a]$ for every
$s \in J_{<\lambda^+}[a]$. -/
@[expose] public def IsPCFGenerator {ι : Type v} (a : ι → Cardinal.{u})
    (lam : Cardinal.{max v u}) (B : Set ι) : Prop :=
  B ∈ pcfIdeal a (Order.succ lam) ∧
  ∀ s ∈ pcfIdeal a (Order.succ lam), s \ B ∈ pcfIdeal a lam

/-- Definitional unfolding of `Cardinal.IsPCFGenerator`. -/
public theorem isPCFGenerator_def {ι : Type v} (a : ι → Cardinal.{u})
    (lam : Cardinal.{max v u}) (B : Set ι) :
    IsPCFGenerator a lam B =
      (B ∈ pcfIdeal a (Order.succ lam) ∧
        ∀ s ∈ pcfIdeal a (Order.succ lam), s \ B ∈ pcfIdeal a lam) :=
  rfl

/-- Characterization of `Cardinal.IsPCFGenerator`. -/
@[grind =]
public theorem isPCFGenerator_iff {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} {B : Set ι} :
    IsPCFGenerator a lam B ↔
      B ∈ pcfIdeal a (Order.succ lam) ∧
      ∀ s ∈ pcfIdeal a (Order.succ lam), s \ B ∈ pcfIdeal a lam :=
  Iff.rfl

/-- If $B$ is a generator for $\lambda$ and $D$ is a maximal ideal realizing $\lambda$ that misses
some $s \in J_{<\lambda^+}[a]$, then $B \notin D$. -/
public theorem IsPCFGenerator.not_mem_of_isMaximal_eq {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} {B : Set ι} (hB : IsPCFGenerator a lam B)
    {D : Order.Ideal (Set ι)} (hD : D.IsMaximal)
    (hlam : IsTrueCofinality D (fun i ↦ (a i).ord.ToType) lam)
    {s : Set ι} (hs : s ∈ pcfIdeal a (Order.succ lam)) (hsD : s ∉ D) :
    B ∉ D := by
  intro hBD
  have hsd : s \ B ∈ D := pcfIdeal_le_of_isMaximal hD hlam (hB.2 s hs)
  have hsub : s ⊆ (s \ B) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  exact hsD (D.lower hsub (D.sup_mem hsd hBD))

/-- Off $\mathrm{pcf}(a)$, the empty set is a PCF generator. -/
public theorem isPCFGenerator_empty_of_not_mem_pcfSet {ι : Type v} {a : ι → Cardinal.{u}}
    {lam : Cardinal.{max v u}} (hlam : lam ∉ pcfSet a) :
    IsPCFGenerator a lam ∅ := by
  refine ⟨(pcfIdeal a (Order.succ lam)).bot_mem, fun s hs D hD hsD κ hκ ↦ ?_⟩
  have hle : κ ≤ lam := Order.le_of_lt_succ (hs D hD (by simpa using hsD) κ hκ)
  exact hle.lt_of_ne fun heq ↦ hlam ⟨D, hD, heq ▸ hκ⟩

/-! ### Section 2: Upper bounds, least upper bounds, and exact upper bounds modulo an ideal -/

/-- A function $g : \iota \to \mathrm{Ord}$ with $g_i \le a_i$ is an upper bound of
$f : \kappa \to \prod_i a_i$ modulo an ideal $J$ if $\{i \mid g_i \le f_\alpha(i)\} \in J$ for
all $\alpha < \kappa$. -/
@[expose] public def IsUpperBoundMod {ι : Type v} {a : ι → Cardinal.{u}} (J : Order.Ideal (Set ι))
    {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType)
    (g : ι → Ordinal.{u}) : Prop :=
  (∀ i, g i ≤ (a i).ord) ∧
  ∀ α : κ.ord.ToType, {i : ι | g i ≤ Ordinal.typein LT.lt (f α i)} ∈ J

/-- Definitional unfolding of `Cardinal.IsUpperBoundMod`. -/
public theorem isUpperBoundMod_def {ι : Type v} {a : ι → Cardinal.{u}} (J : Order.Ideal (Set ι))
    {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType) (g : ι → Ordinal.{u}) :
    IsUpperBoundMod J f g =
      ((∀ i, g i ≤ (a i).ord) ∧
        ∀ α : κ.ord.ToType, {i : ι | g i ≤ Ordinal.typein LT.lt (f α i)} ∈ J) :=
  rfl

/-- Characterization of `Cardinal.IsUpperBoundMod`. -/
@[grind =]
public theorem isUpperBoundMod_iff {ι : Type v} {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)}
    {κ : Cardinal.{w}} {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g : ι → Ordinal.{u}} :
    IsUpperBoundMod J f g ↔
      (∀ i, g i ≤ (a i).ord) ∧
      ∀ α : κ.ord.ToType, {i : ι | g i ≤ Ordinal.typein LT.lt (f α i)} ∈ J :=
  Iff.rfl

/-- A function $g : \iota \to \mathrm{Ord}$ is a least upper bound of $f$ modulo $J$ if it is an
upper bound of $f$ modulo $J$ and satisfies $g \le_J g'$ for every upper bound $g'$ of $f$ modulo
$J$. -/
@[expose] public def IsLeastUpperBoundMod {ι : Type v} {a : ι → Cardinal.{u}}
    (J : Order.Ideal (Set ι)) {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType)
    (g : ι → Ordinal.{u}) : Prop :=
  IsUpperBoundMod J f g ∧
  ∀ g' : ι → Ordinal.{u}, IsUpperBoundMod J f g' → {i : ι | g' i < g i} ∈ J

/-- Definitional unfolding of `Cardinal.IsLeastUpperBoundMod`. -/
public theorem isLeastUpperBoundMod_def {ι : Type v} {a : ι → Cardinal.{u}}
    (J : Order.Ideal (Set ι)) {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType)
    (g : ι → Ordinal.{u}) :
    IsLeastUpperBoundMod J f g =
      (IsUpperBoundMod J f g ∧
        ∀ g' : ι → Ordinal.{u}, IsUpperBoundMod J f g' → {i : ι | g' i < g i} ∈ J) :=
  rfl

/-- Characterization of `Cardinal.IsLeastUpperBoundMod`. -/
@[grind =]
public theorem isLeastUpperBoundMod_iff {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}}
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g : ι → Ordinal.{u}} :
    IsLeastUpperBoundMod J f g ↔
      IsUpperBoundMod J f g ∧
      ∀ g' : ι → Ordinal.{u}, IsUpperBoundMod J f g' → {i : ι | g' i < g i} ∈ J :=
  Iff.rfl

/-- Pointwise minimum of two upper bounds modulo $J$ is an upper bound modulo $J$. -/
public theorem IsUpperBoundMod.min {ι : Type v} {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)}
    {κ : Cardinal.{w}} {f : κ.ord.ToType → ∀ i, (a i).ord.ToType}
    {g₁ g₂ : ι → Ordinal.{u}} (h₁ : IsUpperBoundMod J f g₁) (h₂ : IsUpperBoundMod J f g₂) :
    IsUpperBoundMod J f (fun i ↦ min (g₁ i) (g₂ i)) := by
  refine ⟨fun i ↦ (min_le_left _ _).trans (h₁.1 i), fun α ↦ ?_⟩
  refine J.lower (fun i hi ↦ ?_) (J.sup_mem (h₁.2 α) (h₂.2 α))
  simpa only [Set.mem_ofPred_eq, min_le_iff, Set.mem_union] using hi

/-- Equivalence of `IsLeastUpperBoundMod` with minimality among pointwise-smaller upper bounds
modulo $J$. -/
public theorem isLeastUpperBoundMod_iff_minimal {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}}
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g : ι → Ordinal.{u}} :
    IsLeastUpperBoundMod J f g ↔
      IsUpperBoundMod J f g ∧
      ∀ g' : ι → Ordinal.{u}, (∀ i, g' i ≤ g i) → IsUpperBoundMod J f g' →
        {i : ι | g' i < g i} ∈ J := by
  refine ⟨fun ⟨hg, hmin⟩ ↦ ⟨hg, fun g' _ hg' ↦ hmin g' hg'⟩, fun ⟨hg, hmin⟩ ↦ ⟨hg, fun g' hg' ↦ ?_⟩⟩
  have hsub : {i : ι | g' i < g i} = {i : ι | min (g i) (g' i) < g i} := by
    ext i; simp only [Set.mem_ofPred_eq, min_lt_iff, lt_self_iff_false, false_or]
  rw [hsub]
  exact hmin (fun i ↦ min (g i) (g' i)) (fun i ↦ min_le_left _ _) (hg.min hg')

/-- Any two least upper bounds of $f$ modulo $J$ agree modulo $J$. -/
public theorem IsLeastUpperBoundMod.eq_mod {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}}
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g₁ g₂ : ι → Ordinal.{u}}
    (h₁ : IsLeastUpperBoundMod J f g₁) (h₂ : IsLeastUpperBoundMod J f g₂) :
    {i : ι | g₁ i ≠ g₂ i} ∈ J :=
  J.lower (fun _ hne ↦ lt_or_gt_of_ne hne) (J.sup_mem (h₂.2 g₁ h₁.1) (h₁.2 g₂ h₂.1))

/-- A function $g : \iota \to \mathrm{Ord}$ is an exact upper bound of $f$ modulo $J$ if it is
an upper bound of $f$ modulo $J$ and every $h <_J g$ is dominated modulo $J$ by some $f_\alpha$. -/
@[expose] public def IsExactUpperBoundMod {ι : Type v} {a : ι → Cardinal.{u}}
    (J : Order.Ideal (Set ι)) {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType)
    (g : ι → Ordinal.{u}) : Prop :=
  IsUpperBoundMod J f g ∧
  ∀ h : ι → Ordinal.{u}, {i : ι | g i ≤ h i} ∈ J →
    ∃ α : κ.ord.ToType, {i : ι | Ordinal.typein LT.lt (f α i) ≤ h i} ∈ J

/-- Definitional unfolding of `Cardinal.IsExactUpperBoundMod`. -/
public theorem isExactUpperBoundMod_def {ι : Type v} {a : ι → Cardinal.{u}}
    (J : Order.Ideal (Set ι)) {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType)
    (g : ι → Ordinal.{u}) :
    IsExactUpperBoundMod J f g =
      (IsUpperBoundMod J f g ∧
        ∀ h : ι → Ordinal.{u}, {i : ι | g i ≤ h i} ∈ J →
          ∃ α : κ.ord.ToType, {i : ι | Ordinal.typein LT.lt (f α i) ≤ h i} ∈ J) :=
  rfl

/-- Characterization of `Cardinal.IsExactUpperBoundMod`. -/
@[grind =]
public theorem isExactUpperBoundMod_iff {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}}
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g : ι → Ordinal.{u}} :
    IsExactUpperBoundMod J f g ↔
      IsUpperBoundMod J f g ∧
      ∀ h : ι → Ordinal.{u}, {i : ι | g i ≤ h i} ∈ J →
        ∃ α : κ.ord.ToType, {i : ι | Ordinal.typein LT.lt (f α i) ≤ h i} ∈ J :=
  Iff.rfl

/-- Every exact upper bound of a nonempty family ($\kappa > 0$) modulo $J$ is a least upper
bound modulo $J$. -/
public theorem IsExactUpperBoundMod.isLeastUpperBoundMod {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}} (hκ : 0 < κ)
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType} {g : ι → Ordinal.{u}}
    (hg : IsExactUpperBoundMod J f g) :
    IsLeastUpperBoundMod J f g := by
  classical
  refine ⟨hg.1, fun g' hg' ↦ ?_⟩
  let α₀ : κ.ord.ToType := Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr hκ⟩
  have hzero : {i : ι | g i = 0} ∈ J :=
    J.lower (fun i (hi : g i = 0) ↦ show g i ≤ Ordinal.typein LT.lt (f α₀ i) by
      rw [hi]; exact zero_le) (hg.1.2 α₀)
  let S : Set ι := {i : ι | g' i < g i}
  let h : ι → Ordinal.{u} := fun i ↦ if i ∈ S then g' i else 0
  have hh : {i : ι | g i ≤ h i} ∈ J := by
    refine J.lower (fun i hi ↦ ?_) hzero
    have hgi : g i ≤ h i := hi
    by_cases hiS : i ∈ S
    · exact False.elim (((hiS : g' i < g i).trans_le
        (by simpa only [h, hiS, ↓reduceIte] using hgi)).false)
    · simpa only [Set.mem_ofPred_eq, h, hiS, ↓reduceIte, le_zero_iff] using hgi
  obtain ⟨α, hα⟩ := hg.2 h hh
  refine J.lower (fun i hiS ↦ ?_) (J.sup_mem hα (hg'.2 α))
  rcases le_total (Ordinal.typein LT.lt (f α i)) (g' i) with hle | hle
  · refine Or.inl ?_
    change Ordinal.typein LT.lt (f α i) ≤ if i ∈ S then g' i else 0
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hiS)]
    exact hle
  · exact Or.inr hle

/-- A cofinal family modulo $J$ has the top function $i \mapsto a_i.\mathrm{ord}$ as an exact
upper bound modulo $J$. -/
public theorem IsExactUpperBoundMod.of_cofinal_mod {ι : Type v} {a : ι → Cardinal.{u}}
    (hpos : ∀ i, 0 < a i) {J : Order.Ideal (Set ι)} {κ : Cardinal.{w}}
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType}
    (hcof : ∀ k : ∀ i, (a i).ord.ToType, ∃ α : κ.ord.ToType, J.IdealLt k (f α)) :
    IsExactUpperBoundMod J f (fun i ↦ (a i).ord) := by
  classical
  refine ⟨⟨fun _ ↦ le_rfl, fun α ↦ ?_⟩, fun h hh ↦ ?_⟩
  · have hempty : {i : ι | (a i).ord ≤ Ordinal.typein LT.lt (f α i)} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type LT.lt (f α i)
    exact hempty ▸ J.bot_mem
  · let k : ∀ i, (a i).ord.ToType := fun i ↦
      if hlt : h i < (a i).ord then
        Ordinal.enum LT.lt ⟨h i, by rwa [Ordinal.type_toType]⟩
      else Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (hpos i)⟩
    obtain ⟨α, hα⟩ := hcof k
    refine ⟨α, J.lower (fun i hi ↦ ?_) (J.sup_mem hh hα)⟩
    by_cases hlt : h i < (a i).ord
    · refine Or.inr fun hkf ↦ ?_
      have htypein : Ordinal.typein LT.lt (k i) = h i := by
        simp only [k, hlt, ↓reduceDIte]; exact Ordinal.typein_enum LT.lt _
      exact (htypein ▸ (Ordinal.typein_lt_typein LT.lt).mpr hkf).not_ge hi
    · exact Or.inl (not_lt.mp hlt)

/-- Conversely, a $<_J$-increasing family of regular length $\kappa$ whose exact upper bound is
the top function $i \mapsto a_i.\mathrm{ord}$ witnesses $\mathrm{tcf}(\prod a / J) = \kappa$. -/
public theorem isTrueCofinality_of_isExactUpperBoundMod_top {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)} (hJ : J.IsProper) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {f : κ.ord.ToType → ∀ i, (a i).ord.ToType}
    (hinc : ∀ ⦃α β : κ.ord.ToType⦄, α < β → J.IdealLt (f α) (f β))
    (heub : IsExactUpperBoundMod J f (fun i ↦ (a i).ord)) :
    IsTrueCofinality J (fun i ↦ (a i).ord.ToType) κ := by
  refine ⟨hJ, hκ, f, hinc, fun k ↦ ?_⟩
  let h : ι → Ordinal.{u} := fun i ↦ Ordinal.typein LT.lt (k i)
  have hh : {i : ι | (a i).ord ≤ h i} ∈ J := by
    have hempty : {i : ι | (a i).ord ≤ h i} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, h]
      simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type LT.lt (k i)
    exact hempty ▸ J.bot_mem
  obtain ⟨α, hα⟩ := heub.2 h hh
  exact ⟨α, J.lower (fun i hi ↦ (Ordinal.typein_le_typein LT.lt).mpr hi) hα⟩

private lemma exists_strictMono_of_infinite_wellOrdered {α : Type w}
    [LinearOrder α] [WellFoundedLT α] {T : Set α} (hT : T.Infinite) :
    ∃ s : ℕ → α, StrictMono s ∧ ∀ n, s n ∈ T := by
  classical
  let step : ∀ n : ℕ, (∀ m < n, α) → α := fun n ih ↦
    WellFounded.min wellFounded_lt (T \ Set.range (fun m : Fin n ↦ ih m.1 m.2))
      (hT.sdiff (by
        rw [← Set.image_univ]
        exact (Set.finite_univ : (Set.univ : Set (Fin n)).Finite).image _)).nonempty
  let s : ℕ → α := WellFounded.fix wellFounded_lt step
  have hs_mem : ∀ n, s n ∈ T \ Set.range (fun m : Fin n ↦ s m.1) := fun n ↦ by
    rw [show s n = step n (fun m _ ↦ s m) from WellFounded.fix_eq wellFounded_lt step n]
    exact WellFounded.min_mem wellFounded_lt _ _
  have hs_min : ∀ n (x : α), x ∈ T \ Set.range (fun m : Fin n ↦ s m.1) → s n ≤ x := fun n x hx ↦ by
    rw [show s n = step n (fun m _ ↦ s m) from WellFounded.fix_eq wellFounded_lt step n]
    exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ hx)
  refine ⟨s, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ (hs_mem n).1⟩
  have hmem_succ := hs_mem (n + 1)
  have hmem_n : s (n + 1) ∈ T \ Set.range (fun m : Fin n ↦ s m.1) :=
    ⟨hmem_succ.1, fun ⟨⟨m, hm⟩, hEq⟩ ↦ hmem_succ.2 ⟨⟨m, Nat.lt_succ_of_lt hm⟩, hEq⟩⟩
  exact lt_of_le_of_ne (hs_min n _ hmem_n) fun hEq ↦
    hmem_succ.2 ⟨⟨n, Nat.lt_succ_self n⟩, hEq⟩

/-- **Least Upper Bound Existence Modulo Complete Ideals**: if $J$ is
$(\max(\aleph_0, \#\iota))^+$-complete (closed under unions indexed by types of cardinality
$\le \max(\aleph_0, \#\iota)$), then every sequence $f : \kappa \to \prod_i a_i$ admits a least
upper bound modulo $J$. -/
public theorem exists_isLeastUpperBoundMod_of_complete {ι : Type v} {a : ι → Cardinal.{u}}
    {J : Order.Ideal (Set ι)}
    (hcomp : ∀ {β : Type v}, #β ≤ max ℵ₀ #ι → ∀ E : β → Set ι,
      (∀ b, E b ∈ J) → (⋃ b, E b) ∈ J)
    {κ : Cardinal.{w}} (f : κ.ord.ToType → ∀ i, (a i).ord.ToType) :
    ∃ g : ι → Ordinal.{u}, IsLeastUpperBoundMod J f g := by
  classical
  let θ : Cardinal.{v} := Order.succ (max ℵ₀ #ι)
  let step : ∀ ζ : θ.ord.ToType, (∀ η < ζ, ι → Ordinal.{u}) → (ι → Ordinal.{u}) := fun ζ ih ↦
    let p : ι → Ordinal.{u} := fun i ↦
      sInf (insert (a i).ord (Set.range (fun η : Set.Iio ζ ↦ ih η.1 η.2 i)))
    if hex : ∃ g' : ι → Ordinal.{u}, IsUpperBoundMod J f g' ∧ {i : ι | g' i < p i} ∉ J then
      fun i ↦ min (p i) (Classical.choose hex i)
    else p
  let h : θ.ord.ToType → (ι → Ordinal.{u}) := WellFounded.fix wellFounded_lt step
  let prev : θ.ord.ToType → (ι → Ordinal.{u}) := fun ζ i ↦
    sInf (insert (a i).ord (Set.range (fun η : Set.Iio ζ ↦ h η.1 i)))
  have hprev_mem : ∀ ζ i, prev ζ i = (a i).ord ∨ ∃ η < ζ, prev ζ i = h η i := fun ζ i ↦ by
    rcases Set.mem_insert_iff.mp (csInf_mem (Set.insert_nonempty (a i).ord
        (Set.range (fun η : Set.Iio ζ ↦ h η.1 i)))) with htop | ⟨⟨η, hη⟩, hEq⟩
    · exact Or.inl htop
    · exact Or.inr ⟨η, hη, hEq.symm⟩
  have hprev_le_h : ∀ {η ζ : θ.ord.ToType}, η < ζ → ∀ i, prev ζ i ≤ h η i := fun {η ζ} hηζ i ↦
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ ⟨⟨η, hηζ⟩, rfl⟩)
  have hh_eq : ∀ ζ, h ζ =
      if hex : ∃ g' : ι → Ordinal.{u}, IsUpperBoundMod J f g' ∧ {i : ι | g' i < prev ζ i} ∉ J then
        fun i ↦ min (prev ζ i) (Classical.choose hex i)
      else prev ζ := fun ζ ↦ WellFounded.fix_eq wellFounded_lt step ζ
  have hub : ∀ ζ : θ.ord.ToType, IsUpperBoundMod J f (prev ζ) ∧ IsUpperBoundMod J f (h ζ) := by
    intro ζ
    induction ζ using (wellFounded_lt (α := θ.ord.ToType)).induction with
    | h ζ ih =>
      have hp : IsUpperBoundMod J f (prev ζ) := by
        refine ⟨fun i ↦ csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _), fun α ↦ ?_⟩
        have hsub : {i : ι | prev ζ i ≤ Ordinal.typein LT.lt (f α i)} ⊆
            ⋃ η : Set.Iio ζ, {i : ι | h η.1 i ≤ Ordinal.typein LT.lt (f α i)} := by
          intro i hi
          have hi' : prev ζ i ≤ Ordinal.typein LT.lt (f α i) := hi
          rcases hprev_mem ζ i with htop | ⟨η, hη, hEq⟩
          · have hlt : Ordinal.typein LT.lt (f α i) < (a i).ord := by
              simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type LT.lt (f α i)
            rw [htop] at hi'; exact False.elim (hlt.not_ge hi')
          · exact Set.mem_iUnion.mpr ⟨⟨η, hη⟩, show h η i ≤ Ordinal.typein LT.lt (f α i) from
              hEq ▸ hi'⟩
        have hcard : #(Set.Iio ζ) ≤ max ℵ₀ #ι := Order.le_of_lt_succ
          ((Cardinal.mk_Iio_lt ζ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType θ))
        exact J.lower hsub (hcomp hcard _ fun η ↦ (ih η.1 η.2).2.2 α)
      refine ⟨hp, ?_⟩
      rw [hh_eq ζ]
      split_ifs with hex
      · exact hp.min (Classical.choose_spec hex).1
      · exact hp
  by_contra hnolub
  push Not at hnolub
  have hdrop : ∀ ζ : θ.ord.ToType, ∃ i : ι, h ζ i < prev ζ i := fun ζ ↦ by
    have hex : ∃ g' : ι → Ordinal.{u},
        IsUpperBoundMod J f g' ∧ {i : ι | g' i < prev ζ i} ∉ J := by
      by_contra hno; push Not at hno; exact hnolub (prev ζ) ⟨(hub ζ).1, hno⟩
    have hne : ({i : ι | Classical.choose hex i < prev ζ i}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact (Classical.choose_spec hex).2 (hempty ▸ J.bot_mem)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    rw [hh_eq ζ]
    split_ifs
    exact (min_le_right _ _).trans_lt hi
  let S : ι → Set θ.ord.ToType := fun i ↦ {ζ : θ.ord.ToType | h ζ i < prev ζ i}
  have hS_fin : ∀ i : ι, (S i).Finite := fun i ↦ by
    by_contra hinf
    obtain ⟨s, hs_mono, hs_mem⟩ := exists_strictMono_of_infinite_wellOrdered hinf
    have hdesc : ∀ n : ℕ, h (s (n + 1)) i < h (s n) i := fun n ↦
      (hs_mem (n + 1)).trans_le (hprev_le_h (hs_mono (Nat.lt_succ_self n)) i)
    exact (wellFounded_iff_isEmpty_descending_chain.mp
      (wellFounded_lt (α := Ordinal.{u}))).false ⟨fun n ↦ h (s n) i, hdesc⟩
  have huniv : (Set.univ : Set θ.ord.ToType) = ⋃ i : ι, S i := by
    ext ζ; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact hdrop ζ
  have hcard_le : θ ≤ max ℵ₀ #ι := by
    calc θ = #θ.ord.ToType := (mk_ord_toType θ).symm
      _ = #(⋃ i : ι, S i) := by rw [← huniv, mk_univ]
      _ ≤ Cardinal.sum (fun i : ι ↦ #(S i)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #ι * ⨆ i : ι, #(S i) := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ #ι * ℵ₀ := mul_le_mul_of_nonneg_left
          (ciSup_le' fun i ↦ (Cardinal.lt_aleph0_iff_set_finite.mpr (hS_fin i)).le) zero_le
      _ ≤ max ℵ₀ #ι * max ℵ₀ #ι := mul_le_mul' (le_max_right _ _) (le_max_left _ _)
      _ = max ℵ₀ #ι := Cardinal.mul_eq_self (le_max_left _ _)
  exact (Order.lt_succ (max ℵ₀ #ι)).not_ge hcard_le

/-! ### Section 3: Cofinal $\mathbb{N}$-sequences, $<_{\mathrm{atTop}}$-domination,
  and SSH spectra -/

/-- For a strictly increasing sequence $a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals
with supremum $\tau = \bigsqcup_n a_n$, any family of cardinality $\le \tau$ in $\prod_n a_n$ is
dominated modulo `Filter.atTop` by a single function. -/
public theorem exists_eventuallyLt_of_card_le {a : ℕ → Cardinal.{u}} (hmono : StrictMono a)
    (hreg : ∀ n, (a n).IsRegular) {μ : Cardinal.{u}} (hμ : μ ≤ ⨆ n, a n)
    (F : μ.ord.ToType → ∀ n : ℕ, (a n).ord.ToType) :
    ∃ h : ∀ n : ℕ, (a n).ord.ToType, ∀ α : μ.ord.ToType, ∀ᶠ n in Filter.atTop, F α n < h n := by
  classical
  let τ : Cardinal.{u} := ⨆ n, a n
  have ha_lt_τ : ∀ n, a n < τ := fun n ↦
    (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup Cardinal.bddAbove_of_small (n + 1))
  have hex_bound : ∀ (n : ℕ) (S : Set (a n).ord.ToType), #S < a n →
      ∃ u : (a n).ord.ToType, ∀ y ∈ S, y < u := fun n S hS ↦ by
    have hnc : ¬ IsCofinal S := fun hcof ↦ by
      have hle := Order.cof_le hcof
      rw [Ordinal.cof_toType, (hreg n).cof_ord] at hle
      exact hS.not_ge hle
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨u, hu⟩ := hnc
    exact ⟨u, fun y hy ↦ lt_of_not_ge fun hle ↦ hu ⟨y, hy, hle⟩⟩
  rcases hμ.lt_or_eq with hlt | rfl
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, μ < a N := by
      by_contra hno; push Not at hno; exact hlt.not_ge (ciSup_le' hno)
    let h : ∀ n : ℕ, (a n).ord.ToType := fun n ↦
      if hn : N ≤ n then
        Classical.choose (hex_bound n (Set.range fun α ↦ F α n)
          (Cardinal.mk_range_le.trans_lt ((mk_ord_toType μ).trans_lt
            (hN.trans_le (hmono.monotone hn)))))
      else Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩
    refine ⟨h, fun α ↦ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    have hspec := Classical.choose_spec (hex_bound n (Set.range fun α ↦ F α n)
      (Cardinal.mk_range_le.trans_lt ((mk_ord_toType μ).trans_lt
        (hN.trans_le (hmono.monotone hn)))))
    simpa only [h, hn, ↓reduceDIte] using hspec (F α n) (Set.mem_range_self α)
  · let x : ℕ → τ.ord.ToType := fun k ↦
      Ordinal.enum LT.lt ⟨(a k).ord, by rw [Ordinal.type_toType]; exact ord_lt_ord.mpr (ha_lt_τ k)⟩
    have hx_typein : ∀ k, Ordinal.typein LT.lt (x k) = (a k).ord := fun k ↦
      Ordinal.typein_enum LT.lt _
    have hx_mono : Monotone x := fun k₁ k₂ hk ↦ by
      rw [← not_lt, ← Ordinal.typein_le_typein LT.lt, hx_typein, hx_typein]
      exact ord_le_ord.mpr (hmono.monotone hk)
    have hx_card : ∀ k, #(Set.Iio (x k)) = a k := fun k ↦ by
      have hcard := Ordinal.card_typein (r := (LT.lt : τ.ord.ToType → τ.ord.ToType → Prop)) (x k)
      change (Ordinal.typein LT.lt (x k)).card = #(Set.Iio (x k)) at hcard
      rw [← hcard, hx_typein, card_ord]
    have hx_cof : ∀ α : τ.ord.ToType, ∃ k : ℕ, α < x k := fun α ↦ by
      have hα_lt : #(Set.Iio α) < τ :=
        (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType τ)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, #(Set.Iio α) < a k := by
        by_contra hno; push Not at hno; exact hα_lt.not_ge (ciSup_le' hno)
      refine ⟨k, ?_⟩
      rw [← Ordinal.typein_lt_typein LT.lt, hx_typein, Cardinal.lt_ord]
      have hcard := Ordinal.card_typein (r := (LT.lt : τ.ord.ToType → τ.ord.ToType → Prop)) α
      change (Ordinal.typein LT.lt α).card = #(Set.Iio α) at hcard
      exact hcard.trans_lt hk
    let h : ∀ n : ℕ, (a n).ord.ToType := fun n ↦
      if hn : 0 < n then
        Classical.choose (hex_bound n (Set.range (fun y : Set.Iio (x (n - 1)) ↦ F y.1 n))
          (Cardinal.mk_range_le.trans_lt ((hx_card (n - 1)).trans_lt
            (hmono (Nat.sub_lt hn Nat.zero_lt_one)))))
      else Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩
    refine ⟨h, fun α ↦ ?_⟩
    obtain ⟨k, hk⟩ := hx_cof α
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
    have hnpos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos k) hn
    have hα_lt : α < x (n - 1) := hk.trans_le (hx_mono (Nat.le_sub_one_of_lt hn))
    have hspec := Classical.choose_spec
      (hex_bound n (Set.range (fun y : Set.Iio (x (n - 1)) ↦ F y.1 n))
        (Cardinal.mk_range_le.trans_lt ((hx_card (n - 1)).trans_lt
          (hmono (Nat.sub_lt hnpos Nat.zero_lt_one)))))
    simpa only [h, hnpos, ↓reduceDIte] using hspec (F α n) ⟨⟨α, hα_lt⟩, rfl⟩

/-- Every strictly increasing sequence $a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals
with supremum $\tau = \bigsqcup_n a_n$ admits a strictly $<_{\mathrm{atTop}}$-increasing
sequence of length $\tau^+$ in $\prod_n a_n$. -/
public theorem exists_strictMono_atTop_succ {a : ℕ → Cardinal.{u}} (hmono : StrictMono a)
    (hreg : ∀ n, (a n).IsRegular) :
    ∃ f : (Order.succ (⨆ n, a n)).ord.ToType → ∀ n : ℕ, (a n).ord.ToType,
      ∀ ⦃α β : (Order.succ (⨆ n, a n)).ord.ToType⦄, α < β →
        Ordinal.EventuallyLtMod Filter.atTop (f α) (f β) := by
  classical
  let τ : Cardinal.{u} := ⨆ n, a n
  let step : ∀ α : (Order.succ τ).ord.ToType,
      (∀ β < α, ∀ n : ℕ, (a n).ord.ToType) → (∀ n : ℕ, (a n).ord.ToType) := fun α ih ↦
    let μ : Cardinal.{u} := #(Set.Iio α)
    have hμ_le : μ ≤ τ := Order.le_of_lt_succ
      ((Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType (Order.succ τ)))
    let e : μ.ord.ToType ≃ Set.Iio α := Classical.choice (Cardinal.eq.mp (mk_ord_toType μ))
    Classical.choose (exists_eventuallyLt_of_card_le hmono hreg hμ_le fun γ ↦ ih (e γ).1 (e γ).2)
  let f : (Order.succ τ).ord.ToType → ∀ n : ℕ, (a n).ord.ToType :=
    WellFounded.fix wellFounded_lt step
  refine ⟨f, fun α β hαβ ↦ ?_⟩
  have hfix : f β = step β (fun γ _ ↦ f γ) := WellFounded.fix_eq wellFounded_lt step β
  let μ : Cardinal.{u} := #(Set.Iio β)
  have hμ_le : μ ≤ τ := Order.le_of_lt_succ
    ((Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
      (mk_ord_toType (Order.succ τ)))
  let e : μ.ord.ToType ≃ Set.Iio β := Classical.choice (Cardinal.eq.mp (mk_ord_toType μ))
  have hspec := Classical.choose_spec
    (exists_eventuallyLt_of_card_le hmono hreg hμ_le fun γ ↦ f (e γ).1)
  rw [Ordinal.eventuallyLtMod_iff, hfix]
  simpa only [step, Equiv.apply_symm_apply] using hspec (e.symm ⟨α, hαβ⟩)

private lemma isSingular_iSup_of_strictMono {a : ℕ → Cardinal.{u}} (hmono : StrictMono a)
    (hreg : ∀ n, (a n).IsRegular) :
    (⨆ n, a n).IsSingular ∧ (⨆ n, a n).ord.cof = ℵ₀ := by
  let τ : Cardinal.{u} := ⨆ n, a n
  have ha_lt : ∀ n, a n < τ := fun n ↦
    (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup Cardinal.bddAbove_of_small (n + 1))
  have hτ_gt : ℵ₀ < τ := (hreg 0).aleph0_le.trans_lt (ha_lt 0)
  have hcof_le : τ.ord.cof ≤ ℵ₀ := by
    let x : ℕ → τ.ord.ToType := fun k ↦
      Ordinal.enum LT.lt ⟨(a k).ord, by rw [Ordinal.type_toType]; exact ord_lt_ord.mpr (ha_lt k)⟩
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
  have hnomax : NoMaxOrder τ.ord.ToType := noMaxOrder_ord_toType hτ_gt.le
  have hne : Nonempty τ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr hτ_gt.pos⟩⟩
  have hcof_ge : ℵ₀ ≤ τ.ord.cof := by
    rw [← Ordinal.cof_toType]
    exact Order.aleph0_le_cof
  have hcof_eq : τ.ord.cof = ℵ₀ := le_antisymm hcof_le hcof_ge
  exact ⟨⟨hτ_gt.le, (hcof_eq.trans_lt hτ_gt).ne⟩, hcof_eq⟩

private lemma lt_of_nonprincipal_isTrueCofinality {a : ℕ → Cardinal.{u}} (hmono : StrictMono a)
    (hreg : ∀ n, (a n).IsRegular) {D : Order.Ideal (Set ℕ)}
    (hfin : ∀ s : Set ℕ, s.Finite → s ∈ D) {κ : Cardinal.{u}}
    (htcf : IsTrueCofinality D (fun n ↦ (a n).ord.ToType) κ) :
    (⨆ n, a n) < κ ∧ κ ≤ pseudoPower (⨆ n, a n) := by
  let τ : Cardinal.{u} := ⨆ n, a n
  obtain ⟨hτ_sing, hτ_cof⟩ := isSingular_iSup_of_strictMono hmono hreg
  have ha_lt : ∀ n, a n < τ := fun n ↦
    (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup Cardinal.bddAbove_of_small (n + 1))
  have hlim : ∀ μ < τ, {n : ℕ | a n ≤ μ} ∈ D := fun μ hμ ↦ by
    have hexN : ∃ N : ℕ, μ < a N := by
      by_contra hno; push Not at hno; exact hμ.not_ge (ciSup_le' hno)
    obtain ⟨N, hN⟩ := hexN
    refine hfin _ ((Set.finite_lt_nat N).subset fun n hn ↦ ?_)
    by_contra hge
    exact (hN.trans_le (hmono.monotone (not_lt.mp hge))).not_ge hn
  have hτ_lt_κ : τ < κ := by
    by_contra! hκ_le
    have hκ_lt : κ < τ := hκ_le.lt_of_ne fun heq ↦ by
      have hτ_reg : τ.IsRegular := heq ▸ htcf.isRegular
      exact hτ_sing.not_isRegular hτ_reg
    obtain ⟨hD, _, f, _, hf_cof⟩ := htcf
    let bound : ∀ (n : ℕ), κ < a n →
        {u : (a n).ord.ToType // ∀ x : κ.ord.ToType, f x n < u} := fun n hlt ↦
      let s : Set (a n).ord.ToType := Set.range (fun x : κ.ord.ToType ↦ f x n)
      have hnc : ¬ IsCofinal s := fun hcof ↦ by
        have hle := Order.cof_le hcof
        rw [Ordinal.cof_toType, (hreg n).cof_ord] at hle
        exact hlt.not_ge (hle.trans (Cardinal.mk_range_le.trans_eq (mk_ord_toType κ)))
      have hex : ∃ u : (a n).ord.ToType, ∀ y ∈ s, y < u := by
        rw [IsCofinal, not_forall] at hnc
        obtain ⟨u, hu⟩ := hnc
        exact ⟨u, fun y hy ↦ lt_of_not_ge fun hle ↦ hu ⟨y, hy, hle⟩⟩
      ⟨Classical.choose hex, fun x ↦ Classical.choose_spec hex (f x n) (Set.mem_range_self x)⟩
    let g : ∀ n, (a n).ord.ToType := fun n ↦
      if h : κ < a n then (bound n h).1 else Ordinal.ToType.mk ⟨0, (hreg n).ord_pos⟩
    have hlt_g : ∀ x : κ.ord.ToType, D.IdealLt (f x) g := fun x ↦
      D.lower (fun n hn ↦ by
        by_contra hle
        have hgt : κ < a n := lt_of_not_ge hle
        exact hn ((by simp only [g, hgt, ↓reduceDIte] : g n = (bound n hgt).1) ▸
          (bound n hgt).2 x)) (hlim κ hκ_lt)
    obtain ⟨x₀, hx₀⟩ := hf_cof g
    exact (hlt_g x₀).asymm hD hx₀
  have hκ_le_pp : κ ≤ pseudoPower τ := by
    rw [pseudoPower_def]
    let e : ULift.{u} ℕ ≃ ℕ := Equiv.ulift
    let a' : ULift.{u} ℕ → Cardinal.{u} := fun n ↦ a n.down
    have himg : ∀ P : ℕ → Prop, e '' {n : ULift.{u} ℕ | P n.down} = {n : ℕ | P n} := fun P ↦ by
      ext k; exact ⟨fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm, fun hk ↦ ⟨ULift.up k, hk, rfl⟩⟩
    let J' : Order.Ideal (Set (ULift.{u} ℕ)) :=
      { carrier := {s : Set (ULift.{u} ℕ) | e '' s ∈ D}
        lower' := fun _ _ hst ht ↦ D.lower (Set.image_mono hst) ht
        nonempty' := ⟨∅, by simpa using D.bot_mem⟩
        directed' := fun s hs t ht ↦
          ⟨s ∪ t, show e '' (s ∪ t) ∈ D by rw [Set.image_union]; exact D.sup_mem hs ht,
            Set.subset_union_left, Set.subset_union_right⟩ }
    have hJ'_proper : J'.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ by
      have htop' : e '' (Set.univ : Set (ULift.{u} ℕ)) ∈ D := by rwa [Set.top_eq_univ] at htop
      have heu : e '' (Set.univ : Set (ULift.{u} ℕ)) = (⊤ : Set ℕ) :=
        Set.top_eq_univ ▸ Set.eq_univ_of_forall fun k ↦ ⟨ULift.up k, trivial, rfl⟩
      exact htcf.isProper.top_notMem (heu ▸ htop')
    have htcf' : IsTrueCofinality J' (fun n ↦ (a' n).ord.ToType) κ := by
      obtain ⟨_, hκreg, f, hf_inc, hf_cof⟩ := htcf
      refine ⟨hJ'_proper, hκreg, fun x n ↦ f x n.down, fun x y hxy ↦ ?_, fun g ↦ ?_⟩
      · change e '' {n : ULift.{u} ℕ | ¬ f x n.down < f y n.down} ∈ D
        rw [himg (fun n ↦ ¬ f x n < f y n)]; exact hf_inc hxy
      · obtain ⟨x, hx⟩ := hf_cof (fun n ↦ g (ULift.up n))
        refine ⟨x, ?_⟩
        change e '' {n : ULift.{u} ℕ | ¬ g n < f x n.down} ∈ D
        rw [himg (fun n ↦ ¬ g (ULift.up n) < f x n)]; exact hx
    have hbdd : BddAbove {κ' : Cardinal.{u} |
        ∃ (ι' : Type u) (a'' : ι' → Cardinal.{u}) (J'' : Order.Ideal (Set ι')),
          #ι' ≤ τ.ord.cof ∧ #ι' < τ ∧ (∀ i, (a'' i).IsRegular ∧ a'' i < τ) ∧
          (∀ μ < τ, {i : ι' | a'' i ≤ μ} ∈ J'') ∧
          IsTrueCofinality J'' (fun i ↦ (a'' i).ord.ToType) κ'} := by
      refine ⟨τ ^ τ.ord.cof, ?_⟩
      rintro κ' ⟨ι', a'', J'', hι', _, ha'', _, htcf''⟩
      have h1 : κ' ≤ #(∀ i : ι', (a'' i).ord.ToType) := by
        simpa only [Cardinal.lift_id] using htcf''.le_cardinal_pi
      have hprod : #(∀ i : ι', (a'' i).ord.ToType) = Cardinal.prod a'' := by
        rw [Cardinal.mk_pi]; simp only [mk_ord_toType]
      have hle_pow : Cardinal.prod a'' ≤ τ ^ #ι' :=
        (Cardinal.prod_le_prod a'' (fun _ ↦ τ) fun i ↦ (ha'' i).2.le).trans_eq
          (by simp only [Cardinal.prod_const, Cardinal.lift_id])
      exact h1.trans (hprod.trans_le (hle_pow.trans
        (Cardinal.power_le_power_left hτ_sing.pos.ne' hι')))
    refine le_csSup hbdd ⟨ULift.{u} ℕ, a', J',
      (by simp only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]; exact hτ_cof.ge),
      (by simp only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0];
          exact hτ_cof ▸ hτ_sing.cof_ord_lt),
      fun n ↦ ⟨hreg n.down, ha_lt n.down⟩,
      fun μ hμ ↦ by
        change e '' {n : ULift.{u} ℕ | a n.down ≤ μ} ∈ D
        rw [himg (fun n ↦ a n ≤ μ)]; exact hlim μ hμ,
      htcf'⟩
  exact ⟨hτ_lt_κ, hκ_le_pp⟩

private lemma exists_nonprincipal_maximal_notMem {s : Set ℕ} (hs : s.Infinite) :
    ∃ D : Order.Ideal (Set ℕ), D.IsMaximal ∧ s ∉ D ∧ ∀ t : Set ℕ, t.Finite → t ∈ D := by
  let J : Order.Ideal (Set ℕ) :=
    { carrier := {t : Set ℕ | (t ∩ s).Finite}
      lower' := fun _ _ hle ht₂ ↦ ht₂.subset (Set.inter_subset_inter_left s hle)
      nonempty' := ⟨∅, by simp⟩
      directed' := fun t₁ ht₁ t₂ ht₂ ↦
        ⟨t₁ ∪ t₂, show ((t₁ ∪ t₂) ∩ s).Finite by
            rw [Set.union_inter_distrib_right]; exact ht₁.union ht₂,
          Set.subset_union_left, Set.subset_union_right⟩ }
  have hJ_proper : J.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    intro htop
    have htop' : (Set.univ ∩ s).Finite := by rwa [Set.top_eq_univ] at htop
    exact hs (by simpa only [Set.univ_inter] using htop')
  obtain ⟨D, hJD, hDmax⟩ := hJ_proper.exists_le_maximal
  refine ⟨D, hDmax, fun hsD ↦ ?_, fun t ht ↦ hJD (ht.subset Set.inter_subset_left)⟩
  have hcompl : sᶜ ∈ D := hJD (show (sᶜ ∩ s).Finite by simp)
  have huniv : (⊤ : Set ℕ) ∈ D := by
    rw [Set.top_eq_univ, ← Set.union_compl_self s]
    exact D.sup_mem hsD hcompl
  exact hDmax.toIsProper.top_notMem huniv

/-- Unconditionally under standard Lean axioms, for any strictly increasing sequence
$a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals with supremum $\tau = \bigsqcup_n a_n$,
the PCF ideal $J_{<\tau^+}[a]$ consists precisely of the finite subsets of $\mathbb{N}$. -/
public theorem mem_pcfIdeal_succ_iff_finite_of_strictMono {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular) {s : Set ℕ} :
    s ∈ pcfIdeal a (Order.succ (⨆ n, a n)) ↔ s.Finite := by
  let τ : Cardinal.{u} := ⨆ n, a n
  have ha_lt : ∀ n, a n < τ := fun n ↦
    (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup Cardinal.bddAbove_of_small (n + 1))
  constructor
  · intro hs
    by_contra hinf
    obtain ⟨D, hDmax, hsD, hfin⟩ := exists_nonprincipal_maximal_notMem hinf
    obtain ⟨κ, _, hκ⟩ := exists_mem_pcfOn_of_isMaximal (a := a)
      (fun n ↦ (hreg n).aleph0_le) hDmax hsD
    exact (Order.succ_le_of_lt
      (lt_of_nonprincipal_isTrueCofinality hmono hreg hfin hκ).1).not_gt (hs D hDmax hsD κ hκ)
  · intro hfin
    exact finite_mem_pcfIdeal_of_forall_lt (fun n ↦ (hreg n).pos) hfin (fun n _ ↦ hreg n)
      fun n _ ↦ by simpa only [Cardinal.lift_id'] using (ha_lt n).trans (Order.lt_succ τ)

/-- Unconditionally under standard Lean axioms, for any strictly increasing sequence
$a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals, the singleton $\{n\}$ is a PCF generator
for $a_n$. -/
public theorem isPCFGenerator_singleton_of_strictMono {a : ℕ → Cardinal.{u}}
    (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular) (n : ℕ) :
    IsPCFGenerator a (a n) {n} := by
  refine ⟨finite_mem_pcfIdeal_of_forall_lt (fun k ↦ (hreg k).pos) (Set.finite_singleton n)
    (fun k _ ↦ hreg k) (fun k hk ↦ by
      rw [Set.mem_singleton_iff.mp hk, Cardinal.lift_id']; exact Order.lt_succ _),
    fun s hs D hD hsnD κ hκ ↦ ?_⟩
  have hle : κ ≤ a n := Order.le_of_lt_succ
    (hs D hD (fun hsD ↦ hsnD (D.lower Set.sdiff_subset hsD)) κ hκ)
  refine hle.lt_of_ne fun heq ↦ ?_
  subst heq
  by_cases hfin : ∀ t : Set ℕ, t.Finite → t ∈ D
  · exact (lt_of_nonprincipal_isTrueCofinality hmono hreg hfin hκ).1.not_ge
      (le_ciSup Cardinal.bddAbove_of_small n)
  · push Not at hfin
    obtain ⟨t, htfin, htD⟩ := hfin
    obtain ⟨m, _, hmD⟩ := exists_singleton_notMem_of_finite_notMem htfin htD
    have hDeq : D = principalMaxIdeal m := eq_principalMaxIdeal_of_singleton_notMem hD hmD
    subst hDeq
    have hnm : n = m := hmono.injective
      (hκ.eq (isTrueCofinality_principalMaxIdeal (fun k ↦ (hreg k).pos) (hreg m)))
    subst hnm
    exact hsnD (show n ∉ s \ {n} from fun h ↦ h.2 rfl)

/-- Under Shelah's Strong Hypothesis (`ShelahStrongHypothesis`), for every strictly increasing
sequence $a : \mathbb{N} \to \mathrm{Card}$ of regular cardinals with supremum
$\tau = \bigsqcup_n a_n$, the PCF spectrum is $\mathrm{pcf}(a) =
  \mathrm{range}(a) \cup \{\tau^+\}$. -/
public theorem pcfSet_eq_range_union_succ_of_ssh (hssh : ShelahStrongHypothesis.{u})
    {a : ℕ → Cardinal.{u}} (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular) :
    pcfSet a = Set.range a ∪ {Order.succ (⨆ n, a n)} := by
  let τ : Cardinal.{u} := ⨆ n, a n
  obtain ⟨hτ_sing, _⟩ := isSingular_iSup_of_strictMono hmono hreg
  have hpp : pseudoPower τ = Order.succ τ := hssh.pseudoPower_eq hτ_sing
  ext κ
  simp only [mem_pcfSet_iff, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨D, hD, hκ⟩
    by_cases hfin : ∀ t : Set ℕ, t.Finite → t ∈ D
    · obtain ⟨hτ_lt, hκ_le⟩ := lt_of_nonprincipal_isTrueCofinality hmono hreg hfin hκ
      exact Or.inr (le_antisymm (hκ_le.trans_eq hpp) (Order.succ_le_of_lt hτ_lt))
    · push Not at hfin
      obtain ⟨t, htfin, htD⟩ := hfin
      obtain ⟨m, _, hmD⟩ := exists_singleton_notMem_of_finite_notMem htfin htD
      have hDeq : D = principalMaxIdeal m := eq_principalMaxIdeal_of_singleton_notMem hD hmD
      subst hDeq
      exact Or.inl ⟨m, (hκ.eq (isTrueCofinality_principalMaxIdeal (fun k ↦ (hreg k).pos)
        (hreg m))).symm⟩
  · rintro (⟨n, rfl⟩ | rfl)
    · exact mem_pcfSet_iff.mp (by
        simpa only [Cardinal.lift_id'] using
          mem_pcfSet_of_isRegular (fun k ↦ (hreg k).pos) (hreg n))
    · obtain ⟨D, hDmax, _, hfin⟩ := exists_nonprincipal_maximal_notMem Set.infinite_univ
      obtain ⟨κ, _, hκ⟩ := exists_mem_pcfOn_of_isMaximal (a := a)
        (fun n ↦ (hreg n).aleph0_le) hDmax hDmax.toIsProper.top_notMem
      obtain ⟨hτ_lt, hκ_le⟩ := lt_of_nonprincipal_isTrueCofinality hmono hreg hfin hκ
      exact ⟨D, hDmax, (le_antisymm (hκ_le.trans_eq hpp) (Order.succ_le_of_lt hτ_lt)) ▸ hκ⟩

/-- Under `ShelahStrongHypothesis`, the universal set $\mathbb{N}$ is a PCF generator for
$\tau^+ = (\bigsqcup_n a_n)^+$. -/
public theorem isPCFGenerator_univ_succ_of_ssh (hssh : ShelahStrongHypothesis.{u})
    {a : ℕ → Cardinal.{u}} (hmono : StrictMono a) (hreg : ∀ n, (a n).IsRegular) :
    IsPCFGenerator a (Order.succ (⨆ n, a n)) Set.univ := by
  let τ : Cardinal.{u} := ⨆ n, a n
  refine ⟨?_, fun _ _ ↦ by rw [Set.sdiff_univ]; exact (pcfIdeal a (Order.succ τ)).bot_mem⟩
  rw [univ_mem_pcfIdeal_iff, pcfSet_eq_range_union_succ_of_ssh hssh hmono hreg]
  rintro κ (⟨n, rfl⟩ | rfl)
  · exact ((hmono (Nat.lt_succ_self n)).trans_le
      (le_ciSup Cardinal.bddAbove_of_small (n + 1))).trans
      ((Order.lt_succ τ).trans (Order.lt_succ (Order.succ τ)))
  · exact Order.lt_succ (Order.succ τ)

/-! ### Section 4: Universal cofinality bounds and finite generator decomposition -/

/-- Universal lower bound: any true cofinality $\kappa$ modulo a proper ideal $J$ satisfies
$\kappa \le \mathrm{cof}(\prod_i \alpha_i)$. -/
public theorem le_cof_pi_of_isTrueCofinality {ι : Type v} {α : ι → Type u} [∀ i, Preorder (α i)]
    {J : Order.Ideal (Set ι)} {κ : Cardinal.{max v u}}
    (htcf : IsTrueCofinality J α κ) :
    κ ≤ Order.cof (∀ i, α i) := by
  obtain ⟨hJ, hκreg, f, hf_inc, hf_cof⟩ := htcf
  rw [Order.le_cof_iff]
  intro ℱ hℱ
  by_contra! hlt
  choose idx hidx using fun g : ℱ ↦ hf_cof g.1
  have hnc : ¬ IsCofinal (Set.range idx) := fun hcof ↦ by
    have hle := Order.cof_le hcof
    rw [Ordinal.cof_toType, hκreg.cof_ord] at hle
    exact hlt.not_ge (hle.trans Cardinal.mk_range_le)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨β, hβ⟩ := hnc
  obtain ⟨g, hgmem, hfg⟩ := hℱ (f β)
  have hidx_lt : idx ⟨g, hgmem⟩ < β := lt_of_not_ge fun hle ↦
    hβ ⟨idx ⟨g, hgmem⟩, Set.mem_range_self (⟨g, hgmem⟩ : ℱ), hle⟩
  exact ((hidx ⟨g, hgmem⟩).trans (hf_inc hidx_lt)).not_idealLe hJ (J.idealLe_of_le hfg)

/-- Every cardinal in $\mathrm{pcf}(a)$ is bounded above by $\mathrm{cof}(\prod_i a_i)$. -/
public theorem le_cof_pi_of_mem_pcfSet {ι : Type v} {a : ι → Cardinal.{u}}
    {κ : Cardinal.{max v u}} (hκ : κ ∈ pcfSet a) :
    κ ≤ Order.cof (∀ i, (a i).ord.ToType) :=
  let ⟨_, _, htcf⟩ := hκ; le_cof_pi_of_isTrueCofinality htcf

/-- **Finite Generator Cofinality Theorem**: if every nonempty subset $s \subseteq \iota$ has a
maximum in $\mathrm{pcf}_s(a)$, every $\kappa \in \mathrm{pcf}(a)$ admits a PCF generator $B$
carrying a scale of length $\kappa$ modulo $J_{<\kappa}[a]$, and $\#\mathrm{pcf}(a) \le \mu$
where $\mu = \max \mathrm{pcf}(a)$, then $\mathrm{cof}(\prod_i a_i) = \mu$. -/
public theorem cof_pi_eq_of_isPCFGenerator_family {ι : Type v} [Nonempty ι] {a : ι → Cardinal.{u}}
    (hmax : ∀ s : Set ι, s.Nonempty → ∃ m ∈ pcfOn a s, ∀ κ ∈ pcfOn a s, κ ≤ m)
    (hgen : ∀ κ ∈ pcfSet a, ∃ (B : Set ι) (f : κ.ord.ToType → ∀ i, (a i).ord.ToType),
      IsPCFGenerator a κ B ∧
      ∀ g : ∀ i, (a i).ord.ToType, ∃ α : κ.ord.ToType,
        {i : ι | i ∈ B ∧ ¬ g i < f α i} ∈ pcfIdeal a κ)
    {μ : Cardinal.{max v u}} (hμ_mem : μ ∈ pcfSet a) (hμ_max : ∀ κ ∈ pcfSet a, κ ≤ μ)
    (hcard : #(pcfSet a) ≤ Cardinal.lift.{max v u + 1} μ) :
    Order.cof (∀ i, (a i).ord.ToType) = μ := by
  classical
  refine le_antisymm ?_ (le_cof_pi_of_mem_pcfSet hμ_mem)
  have hle_ulift : #(pcfSet a) ≤ #(ULift.{max v u + 1} μ.ord.ToType) := by
    simpa only [Cardinal.mk_uLift, mk_ord_toType] using hcard
  obtain ⟨emb⟩ := (Cardinal.le_def (pcfSet a) (ULift.{max v u + 1} μ.ord.ToType)).mp hle_ulift
  have : Nonempty (pcfSet a) := ⟨⟨μ, hμ_mem⟩⟩
  let idxMap : μ.ord.ToType → pcfSet a := fun x ↦ Function.invFun emb (ULift.up x)
  have hsurj : Function.Surjective idxMap := fun κ ↦
    ⟨(emb κ).down, Function.leftInverse_invFun emb.injective κ⟩
  choose B f hB hf using fun x : μ.ord.ToType ↦ hgen (idxMap x).1 (idxMap x).2
  let P : Type (max v u) := Σ x : μ.ord.ToType, (idxMap x).1.ord.ToType
  let evalFin : {F : Finset P // F.Nonempty} → (∀ i, (a i).ord.ToType) := fun F i ↦
    F.1.sup' F.2 fun p ↦ f p.1 p.2 i
  have hcover : ∀ (m : Cardinal.{max v u}) (t : Set ι), (∀ κ ∈ pcfOn a t, κ ≤ m) →
      ∀ g : ∀ i, (a i).ord.ToType, ∃ F : Finset P, ∀ i ∈ t, ∃ p ∈ F, g i < f p.1 p.2 i := by
    intro m
    induction m using (wellFounded_lt (α := Cardinal.{max v u})).induction with
    | h m ih =>
      intro t ht g
      by_cases hte : t = ∅
      · exact ⟨∅, fun _ hi ↦ False.elim (by rw [hte] at hi; exact hi)⟩
      · obtain ⟨ν, hν_mem, hν_max⟩ := hmax t (Set.nonempty_iff_ne_empty.mpr hte)
        have hν_le : ν ≤ m := ht ν hν_mem
        obtain ⟨x, hx⟩ := hsurj ⟨ν, pcfOn_subset_pcfSet a t hν_mem⟩
        have hx_val : (idxMap x).1 = ν := congrArg Subtype.val hx
        have ht_succ : t ∈ pcfIdeal a (Order.succ (idxMap x).1) := by
          rw [hx_val, mem_pcfIdeal_iff_forall_pcfOn_lt]
          exact fun κ hκ ↦ Order.lt_succ_of_le (hν_max κ hκ)
        have ht1 : t \ B x ∈ pcfIdeal a (idxMap x).1 := (hB x).2 t ht_succ
        obtain ⟨α, hα⟩ := hf x g
        let t' : Set ι := (t \ B x) ∪ (t ∩ {i : ι | i ∈ B x ∧ ¬ g i < f x α i})
        have ht'_mem : t' ∈ pcfIdeal a (idxMap x).1 :=
          (pcfIdeal a (idxMap x).1).sup_mem ht1
            ((pcfIdeal a (idxMap x).1).lower Set.inter_subset_right hα)
        by_cases ht'e : t' = ∅
        · refine ⟨{⟨x, α⟩}, fun i hit ↦ ⟨⟨x, α⟩, Finset.mem_singleton_self _, ?_⟩⟩
          by_cases hiB : i ∈ B x
          · by_contra hng
            exact absurd (ht'e ▸ (Or.inr ⟨hit, hiB, hng⟩ : i ∈ t')) (Set.notMem_empty i)
          · exact False.elim (absurd (ht'e ▸ (Or.inl ⟨hit, hiB⟩ : i ∈ t')) (Set.notMem_empty i))
        · obtain ⟨m', hm'_mem, hm'_max⟩ := hmax t' (Set.nonempty_iff_ne_empty.mpr ht'e)
          have hm'_lt : m' < m :=
            (hx_val ▸ (mem_pcfIdeal_iff_forall_pcfOn_lt.mp ht'_mem) m' hm'_mem).trans_le hν_le
          obtain ⟨F', hF'⟩ := ih m' hm'_lt t' hm'_max g
          refine ⟨insert ⟨x, α⟩ F', fun i hit ↦ ?_⟩
          by_cases hiB : i ∈ B x
          · by_cases hlt : g i < f x α i
            · exact ⟨⟨x, α⟩, Finset.mem_insert_self _ _, hlt⟩
            · obtain ⟨p, hpF', hpg⟩ := hF' i (Or.inr ⟨hit, hiB, hlt⟩)
              exact ⟨p, Finset.mem_insert_of_mem hpF', hpg⟩
          · obtain ⟨p, hpF', hpg⟩ := hF' i (Or.inl ⟨hit, hiB⟩)
            exact ⟨p, Finset.mem_insert_of_mem hpF', hpg⟩
  have hcof_range : IsCofinal (Set.range evalFin) := fun g ↦ by
    obtain ⟨F, hF⟩ := hcover μ Set.univ (fun κ hκ ↦ hμ_max κ (pcfOn_univ a ▸ hκ)) g
    obtain ⟨p₀, hp₀, _⟩ := hF (Classical.arbitrary ι) (Set.mem_univ _)
    have hFne : F.Nonempty := ⟨p₀, hp₀⟩
    refine ⟨evalFin ⟨F, hFne⟩, Set.mem_range_self (⟨F, hFne⟩ : {F : Finset P // F.Nonempty}),
      fun i ↦ ?_⟩
    obtain ⟨p, hpF, hpg⟩ := hF i (Set.mem_univ i)
    exact le_of_lt (lt_of_lt_of_le hpg (Finset.le_sup' (fun q : P ↦ f q.1 q.2 i) hpF))
  have hμ_inf : ℵ₀ ≤ μ := (IsRegular.of_mem_pcfSet hμ_mem).aleph0_le
  have hP_card : #P ≤ μ := by
    calc #P = Cardinal.sum (fun x : μ.ord.ToType ↦ #(idxMap x).1.ord.ToType) := Cardinal.mk_sigma _
      _ ≤ #μ.ord.ToType * ⨆ x : μ.ord.ToType, #(idxMap x).1.ord.ToType :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ μ * μ := mul_le_mul' (mk_ord_toType μ).le
          (ciSup_le' fun x ↦ (mk_ord_toType (idxMap x).1).trans_le
            (hμ_max (idxMap x).1 (idxMap x).2))
      _ = μ := Cardinal.mul_eq_self hμ_inf
  have hFin_card : #{F : Finset P // F.Nonempty} ≤ μ := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    by_cases hPinf : Infinite P
    · rw [Cardinal.mk_finset_of_infinite P]; exact hP_card
    · have : Finite P := not_infinite_iff_finite.mp hPinf
      have : Fintype P := Fintype.ofFinite P
      exact (Cardinal.lt_aleph0_of_finite (Finset P)).le.trans hμ_inf
  exact (Order.cof_le hcof_range).trans (Cardinal.mk_range_le.trans hFin_card)

/-- If a sequence $a : \mathbb{N} \to \mathrm{Card}$ of cardinals below a regular cardinal
$\kappa$ admits a scale of length $\kappa$ modulo `Filter.atTop`, then
$\mathrm{cof}(\prod_n a_n) = \kappa$. -/
public theorem cof_pi_eq_of_atTop_scale {a : ℕ → Cardinal.{u}} {κ : Cardinal.{u}}
    (hκ_reg : κ.IsRegular) (ha_lt : ∀ n, a n < κ)
    (f : κ.ord.ToType → ∀ n : ℕ, (a n).ord.ToType)
    (hf_inc : ∀ ⦃α β : κ.ord.ToType⦄, α < β → Ordinal.EventuallyLtMod Filter.atTop (f α) (f β))
    (hf_cof : ∀ g : ∀ n : ℕ, (a n).ord.ToType,
      ∃ α : κ.ord.ToType, Ordinal.EventuallyLtMod Filter.atTop g (f α)) :
    Order.cof (∀ n : ℕ, (a n).ord.ToType) = κ := by
  classical
  let Jfin : Order.Ideal (Set ℕ) :=
    { carrier := {s : Set ℕ | s.Finite}
      lower' := fun _ _ hst ht ↦ ht.subset hst
      nonempty' := ⟨∅, Set.finite_empty⟩
      directed' := fun s hs t ht ↦ ⟨s ∪ t, hs.union ht, Set.subset_union_left,
        Set.subset_union_right⟩ }
  have htcf_ideal : IsTrueCofinality Jfin (fun n ↦ (a n).ord.ToType) κ := by
    refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr
      (by rw [Set.top_eq_univ]; exact Set.infinite_univ),
      hκ_reg, f, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp (hf_inc hαβ))
      exact (Set.finite_lt_nat N).subset fun n hn ↦ by
        by_contra hge; exact hn (hN n (not_lt.mp hge))
    · obtain ⟨α, hα⟩ := hf_cof g
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp hα)
      exact ⟨α, (Set.finite_lt_nat N).subset fun n hn ↦ by
        by_contra hge; exact hn (hN n (not_lt.mp hge))⟩
  refine le_antisymm ?_ (le_cof_pi_of_isTrueCofinality htcf_ideal)
  let Q := Σ (α : κ.ord.ToType) (N : ℕ), ∀ k : Fin N, (a k.1).ord.ToType
  let patch : Q → ∀ n : ℕ, (a n).ord.ToType := fun ⟨α, N, h⟩ n ↦
    if hn : n < N then h ⟨n, hn⟩ else f α n
  have hcof_patch : IsCofinal (Set.range patch) := fun g ↦ by
    obtain ⟨α, hα⟩ := hf_cof g
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Ordinal.eventuallyLtMod_iff.mp hα)
    refine ⟨patch ⟨α, N, fun k ↦ g k.1⟩,
      Set.mem_range_self (⟨α, N, fun k ↦ g k.1⟩ : Q), fun n ↦ ?_⟩
    by_cases hn : n < N
    · simp only [patch, hn, ↓reduceDIte, le_rfl]
    · simp only [patch, hn, ↓reduceDIte]; exact (hN n (not_lt.mp hn)).le
  have hprod_lt : ∀ N : ℕ, #(∀ k : Fin N, (a k.1).ord.ToType) < κ := fun N ↦ by
    induction N with
    | zero =>
      simpa using one_lt_aleph0.trans_le hκ_reg.aleph0_le
    | succ N ih =>
      let e : (∀ k : Fin (N + 1), (a k.1).ord.ToType) ≃
          (∀ k : Fin N, (a k.1).ord.ToType) × (a N).ord.ToType :=
        { toFun := fun h ↦ (fun k ↦ h k.castSucc, h (Fin.last N))
          invFun := fun p k ↦ Fin.lastCases p.2 p.1 k
          left_inv := fun h ↦ funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      have hcard : #(∀ k : Fin (N + 1), (a k.1).ord.ToType) =
          #(∀ k : Fin N, (a k.1).ord.ToType) * a N := by
        rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
          mk_ord_toType]
      exact hcard ▸ Cardinal.mul_lt_of_lt hκ_reg.aleph0_le ih (ha_lt N)
  have hQ_card : #Q ≤ κ := by
    calc #Q = Cardinal.sum (fun _ : κ.ord.ToType ↦
            Cardinal.sum (fun N : ℕ ↦ #(∀ k : Fin N, (a k.1).ord.ToType))) := by
          simp only [Q, Cardinal.mk_sigma]
      _ ≤ #κ.ord.ToType * (ℵ₀ * κ) := by
          refine (Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul_of_nonneg_left
            (ciSup_le' fun _ ↦ ?_) zero_le)
          calc Cardinal.sum (fun N : ℕ ↦ #(∀ k : Fin N, (a k.1).ord.ToType))
              ≤ Cardinal.lift.{u} #ℕ * ⨆ N : ℕ, #(∀ k : Fin N, (a k.1).ord.ToType) := by
                simpa only [Cardinal.lift_id] using
                  Cardinal.sum_le_lift_mk_mul_iSup
                    (fun N : ℕ ↦ #(∀ k : Fin N, (a k.1).ord.ToType))
            _ ≤ ℵ₀ * κ := by
                simp only [Cardinal.mk_nat, Cardinal.lift_aleph0]
                exact mul_le_mul_of_nonneg_left (ciSup_le' fun N ↦ (hprod_lt N).le) zero_le
      _ = κ := by
          rw [mk_ord_toType, Cardinal.mul_eq_right hκ_reg.aleph0_le hκ_reg.aleph0_le
            Cardinal.aleph0_ne_zero, Cardinal.mul_eq_self hκ_reg.aleph0_le]
  exact (Order.cof_le hcof_patch).trans (Cardinal.mk_range_le.trans hQ_card)

/-! ### Section 5: Covering-number bounds under SCH and GCH (standard Lean axioms) -/

/-- Universal upper bound: for every infinite cardinal $\tau$,
$\mathrm{cof}([\tau]^{\le \omega}) \le \tau^{\aleph_0}$. -/
public theorem cof_countableSubsetPoset_le_power_aleph0 {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ τ ^ ℵ₀ := by
  have hcard : #(PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ τ ^ ℵ₀ := by
    let φ : Option (ℕ → τ.ord.ToType) → PaperLib.Order.CountableSubsetPoset τ.ord.ToType
      | none => PaperLib.Order.CountableSubsetPoset.ofCountable ∅ Set.countable_empty
      | some f =>
        PaperLib.Order.CountableSubsetPoset.ofCountable (Set.range f) (Set.countable_range f)
    have hsurj : Function.Surjective φ := fun C ↦ by
      rcases (C : Set τ.ord.ToType).eq_empty_or_nonempty with hemp | hne
      · exact ⟨none, PaperLib.Order.CountableSubsetPoset.ext (by simp [φ, hemp])⟩
      · obtain ⟨f, hf⟩ := C.2.exists_eq_range hne
        exact ⟨some f, PaperLib.Order.CountableSubsetPoset.ext hf.symm⟩
    have hpow : ℵ₀ ≤ τ ^ ℵ₀ := hτ.trans (Cardinal.self_le_power τ one_le_aleph0)
    calc #(PaperLib.Order.CountableSubsetPoset τ.ord.ToType)
        ≤ #(Option (ℕ → τ.ord.ToType)) := Cardinal.mk_le_of_surjective hsurj
      _ = #(ℕ → τ.ord.ToType) + 1 := Cardinal.mk_option
      _ = τ ^ ℵ₀ + 1 := by
          rw [Cardinal.mk_arrow, mk_ord_toType, Cardinal.mk_nat, Cardinal.lift_aleph0,
            Cardinal.lift_id']
      _ = τ ^ ℵ₀ := Cardinal.add_eq_left hpow (one_le_aleph0.trans hpow)
  have hcof_univ : IsCofinal (Set.univ : Set (PaperLib.Order.CountableSubsetPoset τ.ord.ToType)) :=
    fun x ↦ ⟨x, Set.mem_univ x, le_rfl⟩
  exact ((Order.cof_le hcof_univ).trans_eq Cardinal.mk_univ).trans hcard

/-- Under the Singular Cardinals Hypothesis (`SingularCardinalsHypothesis`), every cardinal
$\tau > 2^{\aleph_0}$ with countable cofinality satisfies
$\mathrm{cof}([\tau]^{\le \omega}) = \tau^+$. -/
public theorem cof_countableSubsetPoset_eq_succ_of_sch (hsch : SingularCardinalsHypothesis.{u})
    {τ : Cardinal.{u}} (hlt : (2 : Cardinal.{u}) ^ ℵ₀ < τ) (hcof : τ.ord.cof = ℵ₀) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) = Order.succ τ := by
  have hτ : ℵ₀ < τ := (Cardinal.cantor ℵ₀).trans hlt
  refine le_antisymm ?_ (succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 hτ hcof)
  exact (cof_countableSubsetPoset_le_power_aleph0 hτ.le).trans_eq
    (hsch.power_eq_succ_of_cof_ord_le le_rfl hlt hcof.le)

/-- Under `SingularCardinalsHypothesis`, for every cardinal $\tau > 2^{\aleph_0}$,
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$ if $\mathrm{cf}(\tau) > \aleph_0$, and $\tau^+$ if
$\mathrm{cf}(\tau) = \aleph_0$. -/
public theorem cof_countableSubsetPoset_of_sch (hsch : SingularCardinalsHypothesis.{u})
    {τ : Cardinal.{u}} (hlt : (2 : Cardinal.{u}) ^ ℵ₀ < τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) =
      if ℵ₀ < τ.ord.cof then τ else Order.succ τ := by
  have hτ : ℵ₀ < τ := (Cardinal.cantor ℵ₀).trans hlt
  split_ifs with hcof
  · refine le_antisymm ?_ (card_le_cof_countableSubsetPoset hτ)
    exact (cof_countableSubsetPoset_le_power_aleph0 hτ.le).trans_eq
      (hsch.power_eq_self_of_lt_cof_ord le_rfl hlt hcof)
  · have hnomax : NoMaxOrder τ.ord.ToType := noMaxOrder_ord_toType hτ.le
    have hne : Nonempty τ.ord.ToType := ⟨Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr hτ.pos⟩⟩
    have hcof_ge : ℵ₀ ≤ τ.ord.cof := by rw [← Ordinal.cof_toType]; exact Order.aleph0_le_cof
    exact cof_countableSubsetPoset_eq_succ_of_sch hsch hlt
      (le_antisymm (not_lt.mp hcof) hcof_ge)

/-- Full covering-number evaluation under $\mathrm{GCH}$, proved unconditionally under standard
Lean axioms: for every uncountable cardinal $\tau > \aleph_0$,
$\mathrm{cof}([\tau]^{\le \omega}) = \tau$ if $\mathrm{cf}(\tau) > \aleph_0$, and $\tau^+$
otherwise. -/
public theorem cof_countableSubsetPoset_of_gch_unconditional
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν)
    {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) =
      if ℵ₀ < τ.ord.cof then τ else Order.succ τ := by
  have h2 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁ := by rw [hgch ℵ₀ le_rfl, Cardinal.succ_aleph0]
  have h1_le : ℵ₁ ≤ τ := by rw [← Cardinal.succ_aleph0]; exact Order.succ_le_of_lt hτ
  rcases h1_le.eq_or_lt with rfl | hlt
  · have hcof : (ℵ₀ : Cardinal.{u}) < (ℵ₁ : Cardinal.{u}).ord.cof := by
      rw [isRegular_aleph_one.cof_ord]; exact hτ
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcof)]
    exact cof_countableSubsetPoset_aleph_one
  · exact cof_countableSubsetPoset_of_sch (singularCardinalsHypothesis_of_gch hgch) (h2 ▸ hlt)

/-! ### Section 6: Concrete positive and negative witnesses -/

/-- Positive witness: the PCF spectrum of the constant sequence $\aleph_1$ on $\mathbb{N}$ is
$\{\aleph_1\}$. -/
public theorem pcfSet_const_aleph_one :
    pcfSet (fun _ : ℕ ↦ (ℵ₁ : Cardinal.{u})) = {ℵ₁} := by
  simpa only [Cardinal.lift_id'] using pcfSet_const_of_card_lt (ι := ℕ) isRegular_aleph_one
    (by simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
      (Cardinal.aleph0_lt_aleph.mpr zero_lt_one : (ℵ₀ : Cardinal.{u}) < ℵ₁))

/-- Negative witness: $\aleph_0 \notin \mathrm{pcf}(n \mapsto \aleph_1)$. -/
public theorem not_mem_pcfSet_aleph0_const_aleph_one :
    (ℵ₀ : Cardinal.{u}) ∉ pcfSet (fun _ : ℕ ↦ (ℵ₁ : Cardinal.{u})) := by
  rw [pcfSet_const_aleph_one, Set.mem_singleton_iff]
  exact ne_of_lt (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)

/-- Positive witness: the PCF ideal of the constant sequence $\aleph_1$ at threshold $\aleph_1$
is $\bot$. -/
public theorem pcfIdeal_const_aleph_one_eq_bot :
    pcfIdeal (fun _ : ℕ ↦ (ℵ₁ : Cardinal.{u})) ℵ₁ = ⊥ :=
  pcfIdeal_const_eq_bot_of_le isRegular_aleph_one (by rw [Cardinal.lift_id'])

/-- Positive witness: the PCF ideal of the constant sequence $\aleph_1$ at threshold $\aleph_1^+$
is $\top$. -/
public theorem pcfIdeal_const_aleph_one_eq_top :
    pcfIdeal (fun _ : ℕ ↦ (ℵ₁ : Cardinal.{u})) (Order.succ ℵ₁) = ⊤ :=
  pcfIdeal_const_eq_top_of_lt isRegular_aleph_one
    (by simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
      (Cardinal.aleph0_lt_aleph.mpr zero_lt_one : (ℵ₀ : Cardinal.{u}) < ℵ₁))
    (by rw [Cardinal.lift_id']; exact Order.lt_succ ℵ₁)

/-- Positive witness: every $\aleph_{n+1}$ lies in $\mathrm{pcf}(k \mapsto \aleph_{k+1})$. -/
public theorem mem_pcfSet_aleph_nat_succ (n : ℕ) :
    Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{u}) ∈
      pcfSet (fun k : ℕ ↦ Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u})) := by
  have hreg : ∀ k : ℕ, (Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u})).IsRegular := fun k ↦ by
    rw [Nat.cast_add, Nat.cast_one]; exact Cardinal.isRegular_aleph_add_one (k : Ordinal.{u})
  simpa only [Cardinal.lift_id'] using mem_pcfSet_of_isRegular (fun k ↦ (hreg k).pos) (hreg n)

/-- Positive witness: for $a_k = \aleph_{k+1}$, the PCF ideal $J_{<\aleph_\omega^+}[a]$ consists
precisely of the finite subsets of $\mathbb{N}$. -/
public theorem mem_pcfIdeal_aleph_nat_succ_iff_finite {s : Set ℕ} :
    s ∈ pcfIdeal (fun k : ℕ ↦ Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u}))
      (Order.succ (Cardinal.aleph (ω : Ordinal.{u}))) ↔ s.Finite := by
  let a : ℕ → Cardinal.{u} := fun k ↦ Cardinal.aleph ((k + 1 : ℕ) : Ordinal.{u})
  have hmono : StrictMono a := fun j k hjk ↦
    Cardinal.aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.add_lt_add_right hjk 1))
  have hreg : ∀ k : ℕ, (a k).IsRegular := fun k ↦ by
    dsimp only [a]; rw [Nat.cast_add, Nat.cast_one]
    exact Cardinal.isRegular_aleph_add_one (k : Ordinal.{u})
  have hsup : (⨆ k : ℕ, a k) = Cardinal.aleph (ω : Ordinal.{u}) := by
    refine le_antisymm (ciSup_le' fun k ↦ Cardinal.aleph_le_aleph.mpr
      (Ordinal.natCast_lt_omega0 (k + 1)).le) ?_
    by_contra! hlt
    have hinf : ℵ₀ ≤ ⨆ k : ℕ, a k :=
      (Cardinal.aleph0_le_aleph _).trans (le_ciSup Cardinal.bddAbove_of_small 0)
    obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr hinf
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (Cardinal.aleph_lt_aleph.mp (ho.symm ▸ hlt))
    have hle : a k ≤ Cardinal.aleph (k : Ordinal.{u}) :=
      ho.symm ▸ le_ciSup Cardinal.bddAbove_of_small k
    exact (Cardinal.aleph_lt_aleph.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))).not_ge hle
  rw [← hsup]
  exact mem_pcfIdeal_succ_iff_finite_of_strictMono hmono hreg

end PaperLib.Cardinal
