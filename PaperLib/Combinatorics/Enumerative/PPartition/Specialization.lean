module

public import PaperLib.Combinatorics.Enumerative.PPartition.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Classical Specializations of $\mathcal{Z}$-Enriched $P$-Partitions and Witnesses

This module develops the four classical specializations of $\mathcal{Z}$-enriched
$(P, \gamma)$-partitions and concrete non-vacuity and sharpness witnesses:
1. **Plain $P$-partitions (`PaperLib.PPartition.plainZ`,
   `PaperLib.PPartition.IsPlainPPartition`)**: the subset
   $\{n^+ : n \in \mathbb{N}_+\} \subseteq \mathrm{Signed}\, \mathbb{N}_+$, the canonical
   `PaperLib.PPartition.isZPartition_plainZ_iff_of_lt_ne`, `PaperLib.PPartition.plainZEquiv`,
   the chain characterization `PaperLib.PPartition.isPlainPPartition_fin_iff`, and the
   relation-addition equivalences `PaperLib.PPartition.isPlainPPartition_addRel_iff_lt` and
   `PaperLib.PPartition.isPlainPPartition_addRel_iff_le`.
2. **Enriched $P$-partitions (`PaperLib.PPartition.enrichedZ`,
   `PaperLib.PPartition.IsEnrichedPPartition`)**: Stembridge's full signed alphabet
   $\mathrm{Signed}\, \mathbb{N}_+$ (`Set.univ`), equivalence with `IsZPartition`, and chain
   characterization.
3. **Left enriched $P$-partitions (`PaperLib.PPartition.leftEnrichedZ`)**: Petersen's alphabet
   $\mathrm{Signed}\, \mathbb{N} \setminus \{0^-\}$ with minimum element $0^+$.
4. **Exterior-peak enriched $P$-partitions (`PaperLib.PPartition.exteriorZ`)**: the doubly-bounded
   signed alphabet $\mathrm{Signed}\,(\mathrm{WithTop}\, \mathbb{N}) \setminus \{0^-, \top^+\}$
   with explicit chain order lemmas $0^+ < 1^- < 1^+ < \dots < \top^-$.
5. **Non-vacuity and sharpness examples**: positive and negative examples on `Fin 2`, the diamond
   poset `Fin 2 × Fin 2`, relation extension on `Unit ⊕ Unit`, and explicit coefficient
   evaluations of `gf ℚ plainZ` on `Fin 2` and `gf ℚ exteriorZ` on `Fin 1`.

## Main definitions

- `PaperLib.PPartition.plainZ`, `PaperLib.PPartition.IsPlainPPartition`,
  `PaperLib.PPartition.plainZEquiv`: plain $P$-partitions and bijection with `IsZPartition`.
- `PaperLib.PPartition.enrichedZ`, `PaperLib.PPartition.IsEnrichedPPartition`,
  `PaperLib.PPartition.enrichedZEquiv`: Stembridge enriched $P$-partitions.
- `PaperLib.PPartition.leftEnrichedZ`: Petersen left enriched $P$-partition alphabet.
- `PaperLib.PPartition.exteriorZ`: exterior-peak enriched $P$-partition alphabet.

## Main results

- `PaperLib.PPartition.mem_plainZ_iff`, `PaperLib.PPartition.isPlainPPartition_fin_iff`,
  `PaperLib.PPartition.isZPartition_plainZ_iff_of_lt_ne`,
  `PaperLib.PPartition.isPlainPPartition_addRel_iff_lt`,
  `PaperLib.PPartition.isPlainPPartition_addRel_iff_le`.
- `PaperLib.PPartition.isEnrichedPPartition_fin_iff`.
- `PaperLib.PPartition.mem_leftEnrichedZ_iff`,
  `PaperLib.PPartition.pos_zero_le_of_mem_leftEnrichedZ`.
- `PaperLib.PPartition.mem_exteriorZ_iff`,
  `PaperLib.PPartition.exteriorZ_pos_zero_lt_neg_one`,
  `PaperLib.PPartition.exteriorZ_neg_succ_lt_pos_succ`,
  `PaperLib.PPartition.exteriorZ_pos_coe_lt_neg_top`,
  `PaperLib.PPartition.pos_zero_le_of_mem_exteriorZ`,
  `PaperLib.PPartition.le_neg_top_of_mem_exteriorZ`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1 (1997) & Vol. 2 (1999), Cambridge University
  Press.
- J. R. Stembridge, *Enriched P-Partitions*, Trans. Amer. Math. Soc. 349 (1997), 763–788.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Adv. Math. 209 (2007), 561–610.
-/

public section

namespace PaperLib.PPartition

/-! ### 1. Plain $P$-partitions -/

section Plain

/-- The target alphabet $\{n^+ : n \in \mathbb{N}_+\} \subseteq \mathrm{Signed}\, \mathbb{N}_+$
for plain $(P, \gamma)$-partitions. -/
@[expose] def plainZ : Set (Signed ℕ+) := Set.range Signed.pos

/-- Characterization of membership in `PPartition.plainZ`. -/
@[simp, grind =]
lemma mem_plainZ_iff {z : Signed ℕ+} : z ∈ plainZ ↔ z.isPos = true := by
  refine ⟨?_, fun h ↦ ⟨z.val, Signed.ext rfl h.symm⟩⟩
  rintro ⟨n, rfl⟩
  rfl

lemma pos_mem_plainZ (n : ℕ+) : Signed.pos n ∈ plainZ :=
  ⟨n, rfl⟩

lemma neg_notMem_plainZ (n : ℕ+) : Signed.neg n ∉ plainZ := by
  simp

/-- A map $f : P \to \mathbb{N}_+$ is a plain $(P, \gamma)$-partition with respect to a labeling
$\gamma : P \to A$ if for all $x < y$ in $P$, $f(x) \le f(y)$, and $\gamma(y) < \gamma(x)$
implies $f(x) < f(y)$. -/
@[expose] def IsPlainPPartition {P A : Type*} [PartialOrder P] [LT A] (γ : P → A)
    (f : P → ℕ+) : Prop :=
  ∀ ⦃x y : P⦄, x < y → f x ≤ f y ∧ (γ y < γ x → f x < f y)

/-- Definitional characterization of `PPartition.IsPlainPPartition`. -/
theorem isPlainPPartition_def {P A : Type*} [PartialOrder P] [LT A] (γ : P → A)
    (f : P → ℕ+) :
    IsPlainPPartition γ f ↔ ∀ ⦃x y : P⦄, x < y → f x ≤ f y ∧ (γ y < γ x → f x < f y) :=
  Iff.rfl

/-- Characterization of `PaperLib.PPartition.IsPlainPPartition`. -/
lemma isPlainPPartition_iff {P A : Type*} [PartialOrder P] [LT A] {γ : P → A}
    {f : P → ℕ+} :
    IsPlainPPartition γ f ↔ ∀ ⦃x y : P⦄, x < y → f x ≤ f y ∧ (γ y < γ x → f x < f y) :=
  Iff.rfl

/-- Every plain $(P, \gamma)$-partition is monotone. -/
lemma IsPlainPPartition.monotone {P A : Type*} [PartialOrder P] [LT A] {γ : P → A}
    {f : P → ℕ+} (hf : IsPlainPPartition γ f) : Monotone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hf hlt).1

/-- Transport of `PPartition.IsPlainPPartition` along an order isomorphism `e : Q ≃o P`. -/
theorem isPlainPPartition_comp_orderIso_iff {P Q A : Type*} [PartialOrder P] [PartialOrder Q]
    [LT A] {γ : P → A} (e : Q ≃o P) (f : P → ℕ+) :
    IsPlainPPartition (γ ∘ e) (f ∘ e) ↔ IsPlainPPartition γ f := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h (e.lt_iff_lt.mpr hxy)⟩
  simpa using h (e.symm.lt_iff_lt.mpr hxy)

/-- When $\gamma$ takes distinct values on comparable pairs ($x < y \implies \gamma(x) \ne
\gamma(y)$), `IsZPartition plainZ γ` corresponds via $n \mapsto n^+$ to `IsPlainPPartition γ`. -/
theorem isZPartition_plainZ_iff_of_lt_ne {P A : Type*} [PartialOrder P] [LinearOrder A]
    {γ : P → A} (hγ : ∀ ⦃x y : P⦄, x < y → γ x ≠ γ y) (f : P → ℕ+) :
    IsZPartition plainZ γ (fun p ↦ ⟨Signed.pos (f p), pos_mem_plainZ (f p)⟩) ↔
      IsPlainPPartition γ f := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf x y hxy ↦ ?_⟩
  · obtain ⟨hle, hpos, _⟩ := hf hxy
    refine ⟨Signed.pos_le_pos_iff.mp hle, fun hgt ↦ ?_⟩
    refine lt_of_le_of_ne (Signed.pos_le_pos_iff.mp hle) fun heq ↦ ?_
    exact lt_asymm hgt (hpos (f y) (congrArg Signed.pos heq) rfl)
  · obtain ⟨hle, hlt⟩ := hf hxy
    refine ⟨Signed.pos_le_pos_iff.mpr hle, fun n hx hy ↦ ?_, fun n hx _ ↦ by
      exact False.elim (Signed.pos_ne_neg (f x) n hx)⟩
    have hxy_f : f x = f y :=
      Signed.pos_inj.mp (hx.trans hy.symm)
    have hnot : ¬ γ y < γ x := fun hgt ↦ (hlt hgt).ne hxy_f
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hγ hxy)

/-- Canonical bijection between $\mathcal{Z}_{\mathrm{plain}}$-enriched $(P, \gamma)$-partitions
and plain $(P, \gamma)$-partitions when $\gamma : P \to A$ is injective. -/
@[expose] def plainZEquiv {P A : Type*} [PartialOrder P] [LinearOrder A]
    {γ : P → A} (hγ : Function.Injective γ) :
    {f : P → plainZ // IsZPartition plainZ γ f} ≃ {f : P → ℕ+ // IsPlainPPartition γ f} where
  toFun f := ⟨fun p ↦ (f.1 p).1.val, fun x y hxy ↦ by
    obtain ⟨hle, hpos, _⟩ := f.2 hxy
    have hx : (f.1 x).1 = Signed.pos (f.1 x).1.val :=
      Signed.ext rfl (mem_plainZ_iff.mp (f.1 x).2)
    have hy : (f.1 y).1 = Signed.pos (f.1 y).1.val :=
      Signed.ext rfl (mem_plainZ_iff.mp (f.1 y).2)
    have hle' : (f.1 x).1.val ≤ (f.1 y).1.val :=
      Signed.pos_le_pos_iff.mp (hx ▸ hy ▸ hle)
    refine ⟨hle', fun hgt ↦ lt_of_le_of_ne hle' fun heq ↦ ?_⟩
    exact lt_asymm hgt (hpos (f.1 y).1.val (hx.trans (congrArg Signed.pos heq)) hy)⟩
  invFun f := ⟨fun p ↦ ⟨Signed.pos (f.1 p), pos_mem_plainZ (f.1 p)⟩,
    (isZPartition_plainZ_iff_of_lt_ne (fun _ _ hxy ↦ hγ.ne hxy.ne) f.1).mpr f.2⟩
  left_inv f := Subtype.ext (funext fun p ↦ Subtype.ext (Signed.ext rfl
    (mem_plainZ_iff.mp (f.1 p).2).symm))
  right_inv _ := Subtype.ext rfl

@[simp]
lemma plainZEquiv_apply {P A : Type*} [PartialOrder P] [LinearOrder A]
    {γ : P → A} (hγ : Function.Injective γ) (f : {f : P → plainZ // IsZPartition plainZ γ f})
    (p : P) :
    (plainZEquiv hγ f).1 p = (f.1 p).1.val :=
  rfl

@[simp]
lemma plainZEquiv_symm_apply {P A : Type*} [PartialOrder P] [LinearOrder A]
    {γ : P → A} (hγ : Function.Injective γ) (f : {f : P → ℕ+ // IsPlainPPartition γ f})
    (p : P) :
    ((plainZEquiv hγ).symm f).1 p = ⟨Signed.pos (f.1 p), pos_mem_plainZ (f.1 p)⟩ :=
  rfl

/-- `PPartition.plainZEquiv` preserves monomial weights. -/
theorem monWeight_plainZEquiv {P A : Type*} [PartialOrder P] [Fintype P]
    [LinearOrder A] {γ : P → A} (hγ : Function.Injective γ)
    (f : {f : P → plainZ // IsZPartition plainZ γ f}) :
    (∑ p : P, Finsupp.single ((plainZEquiv hγ f).1 p) 1) =
      monWeight (fun p ↦ (f.1 p).1) :=
  rfl

/-- Coefficient of $x^d$ in `gf R plainZ γ` counts plain $(P, \gamma)$-partitions of weight $d$
when $\gamma$ is injective. -/
theorem gf_plainZ_coeff (R : Type*) {P A : Type*} [Semiring R] [PartialOrder P] [Fintype P]
    [LinearOrder A] {γ : P → A} (hγ : Function.Injective γ) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (gf R plainZ γ) =
      (Nat.card {f : P → ℕ+ // IsPlainPPartition γ f ∧ (∑ p : P, Finsupp.single (f p) 1) = d} :
        R) := by
  rw [gf_coeff]
  refine congr_arg Nat.cast (Nat.card_congr ?_)
  exact
    { toFun := fun f ↦
        ⟨(plainZEquiv hγ ⟨f.1, f.2.1⟩).1,
         (plainZEquiv hγ ⟨f.1, f.2.1⟩).2, f.2.2⟩
      invFun := fun f ↦
        ⟨((plainZEquiv hγ).symm ⟨f.1, f.2.1⟩).1,
         ((plainZEquiv hγ).symm ⟨f.1, f.2.1⟩).2, f.2.2⟩
      left_inv := fun f ↦ by
        rcases f with ⟨f, hf, hwf⟩
        refine Subtype.ext ?_
        change ((plainZEquiv hγ).symm ((plainZEquiv hγ) ⟨f, hf⟩)).1 = f
        exact congr_arg Subtype.val ((plainZEquiv hγ).symm_apply_apply ⟨f, hf⟩)
      right_inv := fun f ↦ by
        rcases f with ⟨f, hf, hwf⟩
        refine Subtype.ext ?_
        change ((plainZEquiv hγ) ((plainZEquiv hγ).symm ⟨f, hf⟩)).1 = f
        exact congr_arg Subtype.val ((plainZEquiv hγ).apply_symm_apply ⟨f, hf⟩) }

/-- On the finite chain `Fin n`, `PPartition.IsPlainPPartition` is equivalent to the adjacent
step conditions at all pairs $i < i + 1$. -/
theorem isPlainPPartition_fin_iff {n : ℕ} {A : Type*} [LinearOrder A] {γ : Fin n → A}
    (f : Fin n → ℕ+) :
    IsPlainPPartition γ f ↔
      ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) →
        f i ≤ f ⟨(i : ℕ) + 1, hi⟩ ∧
        (γ ⟨(i : ℕ) + 1, hi⟩ < γ i → f i < f ⟨(i : ℕ) + 1, hi⟩) := by
  refine ⟨fun hf i hi ↦ hf (Fin.lt_def.mpr (Nat.lt_succ_self i.1)), fun hadj x y hxy ↦ ?_⟩
  rw [Fin.lt_def] at hxy
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hxy
  induction d generalizing y with
  | zero =>
    have hy : y = ⟨(x : ℕ) + 1, by omega⟩ := Fin.ext (by omega)
    rw [hy]
    exact hadj x _
  | succ d ih =>
    have hm_lt : (x : ℕ) + 1 + d < n := by omega
    let m : Fin n := ⟨(x : ℕ) + 1 + d, hm_lt⟩
    have hm_gt : (x : ℕ) < (m : ℕ) := by dsimp [m]; omega
    obtain ⟨hle1, hlt1⟩ := ih m hm_gt (by dsimp [m]; omega)
    have hm_succ : (m : ℕ) + 1 < n := by dsimp [m]; omega
    have hy_eq : y = ⟨(m : ℕ) + 1, hm_succ⟩ := Fin.ext (by dsimp [m]; omega)
    obtain ⟨hle2, hlt2⟩ := hadj m hm_succ
    rw [← hy_eq] at hle2 hlt2
    refine ⟨hle1.trans hle2, fun hgt ↦ lt_of_le_of_ne (hle1.trans hle2) fun heq ↦ ?_⟩
    have hxm : f x = f m := le_antisymm hle1 (heq ▸ hle2)
    have hmy : f m = f y := le_antisymm hle2 (heq ▸ hle1)
    have hγ1 : γ x ≤ γ m := le_of_not_gt fun h ↦ (hlt1 h).ne hxm
    have hγ2 : γ m ≤ γ y := le_of_not_gt fun h ↦ (hlt2 h).ne hmy
    exact lt_irrefl _ (lt_of_lt_of_le hgt (hγ1.trans hγ2))

/-- Adding a relation to plain $P$-partitions, descent case: when $v \not\le u$ and
$\gamma(v) < \gamma(u)$, $f$ is a plain $P$-partition for `addRelOrder u v huv` if and only if
$f$ is a plain $P$-partition for $P$ and $f(u) < f(v)$. -/
theorem isPlainPPartition_addRel_iff_lt {P A : Type*} [PartialOrder P] [Preorder A]
    {γ : P → A} {u v : P} (huv : ¬ v ≤ u) (hγ : γ v < γ u) (f : P → ℕ+) :
    @IsPlainPPartition P A (addRelOrder u v huv) _ γ f ↔
      IsPlainPPartition γ f ∧ f u < f v := by
  refine ⟨fun hf ↦ ⟨fun x y hxy ↦ hf (lt_addRelOrder_of_lt huv hxy),
      (hf (addRelOrder_lt_self u v huv)).2 hγ⟩, fun ⟨hf, hlt⟩ x y hxy ↦ ?_⟩
  rcases (addRelOrder_lt_iff huv x y).mp hxy with hxy' | ⟨hxu, hvy⟩
  · exact hf hxy'
  · have hlt_f : f x < f y := ((hf.monotone hxu).trans_lt hlt).trans_le (hf.monotone hvy)
    exact ⟨hlt_f.le, fun _ ↦ hlt_f⟩

/-- Adding a relation to plain $P$-partitions, ascent case: when $v \not\le u$ and
$\gamma(u) < \gamma(v)$, $f$ is a plain $P$-partition for `addRelOrder u v huv` if and only if
$f$ is a plain $P$-partition for $P$ and $f(u) \le f(v)$. -/
theorem isPlainPPartition_addRel_iff_le {P A : Type*} [PartialOrder P] [LinearOrder A]
    {γ : P → A} {u v : P} (huv : ¬ v ≤ u) (hγ : γ u < γ v) (f : P → ℕ+) :
    @IsPlainPPartition P A (addRelOrder u v huv) _ γ f ↔
      IsPlainPPartition γ f ∧ f u ≤ f v := by
  refine ⟨fun hf ↦ ⟨fun x y hxy ↦ hf (lt_addRelOrder_of_lt huv hxy),
      (hf (addRelOrder_lt_self u v huv)).1⟩, fun ⟨hf, hle⟩ x y hxy ↦ ?_⟩
  rcases (addRelOrder_lt_iff huv x y).mp hxy with hxy' | ⟨hxu, hvy⟩
  · exact hf hxy'
  · have hle_f : f x ≤ f y := (hf.monotone hxu).trans (hle.trans (hf.monotone hvy))
    refine ⟨hle_f, fun hgt ↦ lt_of_le_of_ne hle_f fun heq ↦ ?_⟩
    have hfxu : f x = f u :=
      le_antisymm (hf.monotone hxu) (heq.symm ▸ (hle.trans (hf.monotone hvy)))
    have hfvy : f v = f y := le_antisymm (hf.monotone hvy) (heq.symm ▸ (hf.monotone hxu).trans hle)
    have hγxu : γ x ≤ γ u := by
      rcases hxu.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact le_of_not_gt fun h ↦ ((hf hlt).2 h).ne hfxu
    have hγvy : γ v ≤ γ y := by
      rcases hvy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact le_of_not_gt fun h ↦ ((hf hlt).2 h).ne hfvy
    exact lt_asymm hgt ((hγxu.trans_lt hγ).trans_le hγvy)

end Plain

/-! ### 2. Enriched, left enriched, and exterior-peak enriched $P$-partitions -/

section EnrichedAndLeft

/-- The target alphabet $\mathrm{Signed}\, \mathbb{N}_+$ (`Set.univ`) for Stembridge's enriched
$(P, \gamma)$-partitions. -/
@[expose] def enrichedZ : Set (Signed ℕ+) := Set.univ

@[simp]
lemma mem_enrichedZ (z : Signed ℕ+) : z ∈ enrichedZ :=
  trivial

/-- A map $f : P \to \mathrm{Signed}\, \mathbb{N}_+$ is an enriched $(P, \gamma)$-partition if
for all $x < y$ in $P$, $f(x) \le f(y)$, $f(x) = f(y) = n^+$ implies $\gamma(x) < \gamma(y)$, and
$f(x) = f(y) = n^-$ implies $\gamma(y) < \gamma(x)$. -/
@[expose] def IsEnrichedPPartition {P A : Type*} [PartialOrder P] [LT A] (γ : P → A)
    (f : P → Signed ℕ+) : Prop :=
  ∀ ⦃x y : P⦄, x < y →
    f x ≤ f y ∧
    (∀ n : ℕ+, f x = Signed.pos n → f y = Signed.pos n → γ x < γ y) ∧
    (∀ n : ℕ+, f x = Signed.neg n → f y = Signed.neg n → γ y < γ x)

/-- Definitional characterization of `PPartition.IsEnrichedPPartition`. -/
theorem isEnrichedPPartition_def {P A : Type*} [PartialOrder P] [LT A] (γ : P → A)
    (f : P → Signed ℕ+) :
    IsEnrichedPPartition γ f ↔
      ∀ ⦃x y : P⦄, x < y →
        f x ≤ f y ∧
        (∀ n : ℕ+, f x = Signed.pos n → f y = Signed.pos n → γ x < γ y) ∧
        (∀ n : ℕ+, f x = Signed.neg n → f y = Signed.neg n → γ y < γ x) :=
  Iff.rfl

/-- Characterization of `PaperLib.PPartition.IsEnrichedPPartition`. -/
lemma isEnrichedPPartition_iff {P A : Type*} [PartialOrder P] [LT A] {γ : P → A}
    {f : P → Signed ℕ+} :
    IsEnrichedPPartition γ f ↔
      ∀ ⦃x y : P⦄, x < y →
        f x ≤ f y ∧
        (∀ n : ℕ+, f x = Signed.pos n → f y = Signed.pos n → γ x < γ y) ∧
        (∀ n : ℕ+, f x = Signed.neg n → f y = Signed.neg n → γ y < γ x) :=
  Iff.rfl

/-- Canonical weight-preserving bijection between `IsZPartition enrichedZ γ` and
`IsEnrichedPPartition γ`. -/
@[expose] def enrichedZEquiv {P A : Type*} [PartialOrder P] [LT A] (γ : P → A) :
    {f : P → enrichedZ // IsZPartition enrichedZ γ f} ≃
      {f : P → Signed ℕ+ // IsEnrichedPPartition γ f} where
  toFun f := ⟨fun p ↦ (f.1 p).1, f.2⟩
  invFun f := ⟨fun p ↦ ⟨f.1 p, trivial⟩, f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp]
lemma enrichedZEquiv_apply {P A : Type*} [PartialOrder P] [LT A] (γ : P → A)
    (f : {f : P → enrichedZ // IsZPartition enrichedZ γ f}) (p : P) :
    (enrichedZEquiv γ f).1 p = (f.1 p).1 :=
  rfl

/-- On `Fin n`, `PPartition.IsEnrichedPPartition` holds if and only if the condition holds on
adjacent pairs $i < i + 1$. -/
theorem isEnrichedPPartition_fin_iff {n : ℕ} {A : Type*} [Preorder A] {γ : Fin n → A}
    (f : Fin n → Signed ℕ+) :
    IsEnrichedPPartition γ f ↔
      ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) →
        f i ≤ f ⟨(i : ℕ) + 1, hi⟩ ∧
        (∀ k : ℕ+, f i = Signed.pos k → f ⟨(i : ℕ) + 1, hi⟩ = Signed.pos k →
          γ i < γ ⟨(i : ℕ) + 1, hi⟩) ∧
        (∀ k : ℕ+, f i = Signed.neg k → f ⟨(i : ℕ) + 1, hi⟩ = Signed.neg k →
          γ ⟨(i : ℕ) + 1, hi⟩ < γ i) := by
  let f' : Fin n → enrichedZ := fun i ↦ ⟨f i, trivial⟩
  simpa [f', IsEnrichedPPartition, isZPartition_iff] using
    isZPartition_fin_iff (Z := enrichedZ) (γ := γ) f'

/-- The target alphabet $\{z \in \mathrm{Signed}\, \mathbb{N} \mid z \ne 0^-\}$ for Petersen's
left enriched $P$-partitions, ordered by $0^+ < 1^- < 1^+ < 2^- < 2^+ < \dots$. -/
@[expose] def leftEnrichedZ : Set (Signed ℕ) := {z | z ≠ Signed.neg 0}

/-- Characterization of membership in `PPartition.leftEnrichedZ`. -/
@[simp, grind =]
lemma mem_leftEnrichedZ_iff {z : Signed ℕ} : z ∈ leftEnrichedZ ↔ z ≠ Signed.neg 0 :=
  Iff.rfl

lemma pos_zero_mem_leftEnrichedZ : Signed.pos 0 ∈ leftEnrichedZ := by
  simp

lemma neg_zero_notMem_leftEnrichedZ : Signed.neg 0 ∉ leftEnrichedZ := by
  simp

/-- $0^+$ is the least element of `PPartition.leftEnrichedZ`. -/
lemma pos_zero_le_of_mem_leftEnrichedZ {z : Signed ℕ} (hz : z ∈ leftEnrichedZ) :
    Signed.pos 0 ≤ z := by
  rw [mem_leftEnrichedZ_iff] at hz
  rcases Signed.eq_neg_or_pos z with h | h <;> rw [h] at hz ⊢
  · rw [Signed.pos_le_neg_iff]
    exact Nat.pos_of_ne_zero (fun h0 ↦ hz (congrArg Signed.neg h0))
  · exact Signed.pos_le_pos_iff.mpr (Nat.zero_le _)

/-- In `Signed ℕ`, $0^+ < 1^-$. -/
lemma leftEnrichedZ_pos_lt_neg_one : Signed.pos (0 : ℕ) < Signed.neg 1 :=
  Signed.pos_lt_neg_iff.mpr Nat.zero_lt_one

end EnrichedAndLeft

section ExteriorPeak

/-- The doubly-bounded target alphabet
$\{z \in \mathrm{Signed}\,(\mathrm{WithTop}\, \mathbb{N}) \mid z \ne 0^- \land z \ne \top^+\}$
for exterior-peak enriched $P$-partitions, ordered by
$0^+ < 1^- < 1^+ < 2^- < 2^+ < \dots < \top^-$. -/
@[expose] def exteriorZ : Set (Signed (WithTop ℕ)) :=
  {z | z ≠ Signed.neg 0 ∧ z ≠ Signed.pos ⊤}

/-- Characterization of membership in `PPartition.exteriorZ`. -/
@[simp, grind =]
lemma mem_exteriorZ_iff {z : Signed (WithTop ℕ)} :
    z ∈ exteriorZ ↔ z ≠ Signed.neg 0 ∧ z ≠ Signed.pos ⊤ :=
  Iff.rfl

lemma pos_zero_mem_exteriorZ : Signed.pos (0 : WithTop ℕ) ∈ exteriorZ := by
  simp

lemma neg_top_mem_exteriorZ : Signed.neg (⊤ : WithTop ℕ) ∈ exteriorZ := by
  simp

/-- In `Signed (WithTop ℕ)`, $0^+ < 1^-$. -/
lemma exteriorZ_pos_zero_lt_neg_one : Signed.pos (0 : WithTop ℕ) < Signed.neg 1 :=
  Signed.pos_lt_neg_iff.mpr (WithTop.coe_lt_coe.mpr Nat.zero_lt_one)

/-- In `Signed (WithTop ℕ)`, $(n + 1)^- < (n + 1)^+$ for every $n \in \mathbb{N}$. -/
lemma exteriorZ_neg_succ_lt_pos_succ (n : ℕ) :
    Signed.neg ((n + 1 : ℕ) : WithTop ℕ) < Signed.pos ((n + 1 : ℕ) : WithTop ℕ) :=
  Signed.neg_lt_pos _

/-- In `Signed (WithTop ℕ)`, $(n + 1)^+ < (n + 2)^-$ for every $n \in \mathbb{N}$. -/
lemma exteriorZ_pos_succ_lt_neg_succ (n : ℕ) :
    Signed.pos ((n + 1 : ℕ) : WithTop ℕ) < Signed.neg ((n + 2 : ℕ) : WithTop ℕ) :=
  Signed.pos_lt_neg_iff.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self (n + 1)))

/-- In `Signed (WithTop ℕ)`, $n^+ < \top^-$ for every $n \in \mathbb{N}$. -/
lemma exteriorZ_pos_coe_lt_neg_top (n : ℕ) :
    Signed.pos (n : WithTop ℕ) < Signed.neg ⊤ :=
  Signed.pos_lt_neg_iff.mpr (WithTop.coe_lt_top n)

/-- In `Signed (WithTop ℕ)`, $n^- < \top^-$ for every $n \in \mathbb{N}$. -/
lemma exteriorZ_neg_coe_lt_neg_top (n : ℕ) :
    Signed.neg (n : WithTop ℕ) < Signed.neg ⊤ :=
  Signed.neg_lt_neg_iff.mpr (WithTop.coe_lt_top n)

/-- $0^+$ is the least element of `PPartition.exteriorZ`. -/
lemma pos_zero_le_of_mem_exteriorZ {z : Signed (WithTop ℕ)} (hz : z ∈ exteriorZ) :
    Signed.pos 0 ≤ z := by
  rw [mem_exteriorZ_iff] at hz
  rcases Signed.eq_neg_or_pos z with h | h <;> rw [h] at hz ⊢
  · rw [Signed.pos_le_neg_iff]
    exact lt_of_le_of_ne bot_le (fun h0 ↦ hz.1 (congrArg Signed.neg h0.symm))
  · exact Signed.pos_le_pos_iff.mpr bot_le

/-- $\top^-$ is the greatest element of `PPartition.exteriorZ`. -/
lemma le_neg_top_of_mem_exteriorZ {z : Signed (WithTop ℕ)} (hz : z ∈ exteriorZ) :
    z ≤ Signed.neg ⊤ := by
  rw [mem_exteriorZ_iff] at hz
  rcases Signed.eq_neg_or_pos z with h | h <;> rw [h] at hz ⊢
  · exact Signed.neg_le_neg_iff.mpr le_top
  · rw [Signed.pos_le_neg_iff]
    exact lt_top_iff_ne_top.mpr (fun htop ↦ hz.2 (congrArg Signed.pos htop))

end ExteriorPeak

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Reversed labeling $0 \mapsto 1, 1 \mapsto 0$ on `Fin 2`. -/
def finTwoRevLabeling : Fin 2 → ℕ := fun i ↦ 1 - i.1

/-- Strictly increasing map $0 \mapsto 1, 1 \mapsto 2$ on `Fin 2`. -/
def finTwoStrictMap : Fin 2 → ℕ+ := fun i ↦ ⟨i.1 + 1, Nat.succ_pos _⟩

/-- Non-natural injective labeling on the diamond poset `Fin 2 × Fin 2`. -/
def diamondLabeling : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 2
  | (0, 1) => 0
  | (1, 0) => 3
  | (1, 1) => 1

/-- Plain $P$-partition on `Fin 2 × Fin 2` for `PPartition.diamondLabeling`. -/
def diamondPlainMap : Fin 2 × Fin 2 → ℕ+
  | (0, 0) => 1
  | (0, 1) => 2
  | (1, 0) => 1
  | (1, 1) => 3

/-- Positive witness on `Fin 2`: with reversed labeling $0 \mapsto 1, 1 \mapsto 0$, the strictly
increasing map $0 \mapsto 1, 1 \mapsto 2$ is a plain $P$-partition. -/
theorem isPlainPPartition_finTwoRev_pos :
    IsPlainPPartition finTwoRevLabeling finTwoStrictMap := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> revert hxy <;> decide

/-- Negative witness on `Fin 2`: with reversed labeling $0 \mapsto 1, 1 \mapsto 0$, the constant
map $1$ fails to be a plain $P$-partition. -/
theorem not_isPlainPPartition_finTwoRev_const :
    ¬ IsPlainPPartition finTwoRevLabeling (fun _ ↦ (1 : ℕ+)) := by
  intro h
  have h01 := h (show (0 : Fin 2) < 1 by decide)
  have hlt := h01.2 (by decide)
  exact (lt_irrefl (1 : ℕ+)) hlt

/-- Positive witness on `Fin 2` for enriched $P$-partitions: with identity labeling `id`, the
constant map $1^+$ is an enriched $P$-partition. -/
theorem isEnrichedPPartition_finTwo_pos_const :
    IsEnrichedPPartition (id : Fin 2 → Fin 2) (fun _ ↦ Signed.pos 1) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · exact absurd hxy (lt_irrefl _)
  · exact ⟨le_rfl, fun _ _ _ ↦ by decide, fun _ h _ ↦ absurd h (by simp)⟩
  · exact absurd hxy (by decide)
  · exact absurd hxy (lt_irrefl _)

/-- Negative witness on `Fin 2` for enriched $P$-partitions: with identity labeling `id`, the
constant map $1^-$ fails to be an enriched $P$-partition. -/
theorem not_isEnrichedPPartition_finTwo_neg_const :
    ¬ IsEnrichedPPartition (id : Fin 2 → Fin 2) (fun _ ↦ Signed.neg 1) := by
  intro h
  have h01 := (h (show (0 : Fin 2) < 1 by decide)).2.2 1 rfl rfl
  exact absurd h01 (by decide)

/-- Positive witness on the diamond poset `Fin 2 × Fin 2`: `diamondPlainMap` is a plain
$P$-partition with respect to `diamondLabeling`. -/
theorem isPlainPPartition_diamond_pos :
    IsPlainPPartition diamondLabeling diamondPlainMap := by
  intro x y hxy
  rw [Prod.lt_iff] at hxy
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> revert hxy <;> decide

/-- Negative witness on the diamond poset `Fin 2 × Fin 2`: the constant map $1$ fails to be a
plain $P$-partition with respect to `diamondLabeling`. -/
theorem not_isPlainPPartition_diamond_const :
    ¬ IsPlainPPartition diamondLabeling (fun _ ↦ (1 : ℕ+)) := by
  intro h
  have h01 : ((0, 0) : Fin 2 × Fin 2) < (0, 1) := Prod.lt_iff.mpr (by decide)
  have hlt := (h h01).2 (by decide)
  exact (lt_irrefl (1 : ℕ+)) hlt

/-- Canonical bijection identifying `Fin 2` with the 2-element discrete poset `Unit ⊕ Unit`. -/
@[expose] def unitSumEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

/-- Positive witness for `PPartition.addRelOrder` on the 2-element antichain `Unit ⊕ Unit`:
sending $0 \mapsto \mathrm{inl}\,(), 1 \mapsto \mathrm{inr}\,()$ is a linear extension when
adjoining $\mathrm{inl}\,() < \mathrm{inr}\,()$. -/
theorem isLinearExtension_addRelOrder_unitSum :
    @Equiv.IsLinearExtension (Fin 2) (Unit ⊕ Unit) _
      (addRelOrder (Sum.inl ()) (Sum.inr ()) Sum.not_inr_le_inl).toLE unitSumEquiv := by
  rw [isLinearExtension_addRelOrder_iff]
  refine ⟨fun i j hij ↦ ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> dsimp [unitSumEquiv] at hij
  · exact le_rfl
  · exact absurd hij Sum.not_inl_le_inr
  · exact absurd hij Sum.not_inr_le_inl
  · exact le_rfl

/-- Negative witness for `PPartition.addRelOrder` on the 2-element antichain `Unit ⊕ Unit`:
reversing `unitSumEquiv` fails to be a linear extension once $\mathrm{inl}\,() < \mathrm{inr}\,()$
is adjoined. -/
theorem not_isLinearExtension_addRelOrder_unitSum_swap :
    ¬ @Equiv.IsLinearExtension (Fin 2) (Unit ⊕ Unit) _
      (addRelOrder (Sum.inl ()) (Sum.inr ()) Sum.not_inr_le_inl).toLE
      ((Equiv.swap (0 : Fin 2) 1).trans unitSumEquiv) := by
  rw [isLinearExtension_addRelOrder_iff]
  intro ⟨_, hlt⟩
  have h0 : ((Equiv.swap (0 : Fin 2) 1).trans unitSumEquiv).symm (Sum.inl ()) = 1 := rfl
  have h1 : ((Equiv.swap (0 : Fin 2) 1).trans unitSumEquiv).symm (Sum.inr ()) = 0 := rfl
  rw [h0, h1] at hlt
  exact absurd hlt (by decide)

/-- Positive and negative plain $P$-partition witness for `PaperLib.PPartition.addRelOrder` on
`Unit ⊕ Unit`: `Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)` is a plain partition of the discrete poset
with labeling $u \mapsto 1, v \mapsto 0$, yet fails after adjoining $u < v$, whereas
`Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)` succeeds. -/
private theorem plainPPartition_addRelOrder_unitSum_witness :
    let u : Unit ⊕ Unit := Sum.inl ()
    let v : Unit ⊕ Unit := Sum.inr ()
    let huv : ¬ v ≤ u := Sum.not_inr_le_inl
    let γ : Unit ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let fBad : Unit ⊕ Unit → ℕ+ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
    let fGood : Unit ⊕ Unit → ℕ+ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
    IsPlainPPartition γ fBad ∧
      ¬ @IsPlainPPartition (Unit ⊕ Unit) ℕ (addRelOrder u v huv) _ γ fBad ∧
      @IsPlainPPartition (Unit ⊕ Unit) ℕ (addRelOrder u v huv) _ γ fGood := by
  intro u v huv γ fBad fGood
  have hBadP : IsPlainPPartition γ fBad := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
    · exact absurd (Sum.inl_lt_inl_iff.mp hxy) (lt_irrefl ())
    · exact absurd hxy Sum.not_inl_lt_inr
    · exact absurd hxy Sum.not_inr_lt_inl
    · exact absurd (Sum.inr_lt_inr_iff.mp hxy) (lt_irrefl ())
  refine ⟨hBadP, ?_, ?_⟩
  · rw [isPlainPPartition_addRel_iff_lt huv (by decide : γ v < γ u)]
    intro ⟨_, hlt⟩
    exact absurd hlt (by decide)
  · rw [isPlainPPartition_addRel_iff_lt huv (by decide : γ v < γ u)]
    refine ⟨?_, by decide⟩
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
    · exact absurd (Sum.inl_lt_inl_iff.mp hxy) (lt_irrefl ())
    · exact absurd hxy Sum.not_inl_lt_inr
    · exact absurd hxy Sum.not_inr_lt_inl
    · exact absurd (Sum.inr_lt_inr_iff.mp hxy) (lt_irrefl ())

/-- Coefficient evaluation of `gf ℚ plainZ` on `Fin 2` with the natural labeling `id`:
the coefficient of $x_1^2$ equals $1$. -/
theorem gf_plainZ_finTwo_id_coeff :
    MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 2) (gf ℚ plainZ (id : Fin 2 → Fin 2)) = 1 := by
  rw [gf_coeff]
  have hpart : IsZPartition plainZ (id : Fin 2 → Fin 2)
      (fun _ ↦ ⟨Signed.pos 1, pos_mem_plainZ 1⟩) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · exact ⟨le_rfl, fun _ _ _ ↦ by decide, fun _ h _ ↦ absurd h (by simp)⟩
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)
  have hwt : monWeight (fun _ : Fin 2 ↦ Signed.pos (1 : ℕ+)) = Finsupp.single (1 : ℕ+) 2 := by
    rw [monWeight_def, Fin.sum_univ_two, ← Finsupp.single_add]
    rfl
  have : Unique {f : Fin 2 → plainZ // IsZPartition plainZ (id : Fin 2 → Fin 2) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (1 : ℕ+) 2} :=
    { default := ⟨fun _ ↦ ⟨Signed.pos 1, pos_mem_plainZ 1⟩, hpart, hwt⟩
      uniq := fun f ↦ Subtype.ext (funext fun p ↦ Subtype.ext (by
        have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) p
        rw [f.2.2] at hmem
        have hval := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
        exact Signed.ext hval (mem_plainZ_iff.mp (f.1 p).2))) }
  rw [Nat.card_unique, Nat.cast_one]

/-- Coefficient evaluation of `gf ℚ plainZ` on `Fin 2` with the reversed labeling
`Equiv.swap 0 1`: the coefficient of $x_1^2$ equals $0$. -/
theorem gf_plainZ_finTwo_swap_coeff_zero :
    MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 2)
      (gf ℚ plainZ (Equiv.swap (0 : Fin 2) 1)) = 0 := by
  rw [gf_coeff]
  have hEmpty : IsEmpty {f : Fin 2 → plainZ //
      IsZPartition plainZ (Equiv.swap (0 : Fin 2) 1) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (1 : ℕ+) 2} :=
    ⟨fun f ↦ by
      have hval : ∀ p : Fin 2, (f.1 p).1 = Signed.pos 1 := fun p ↦ by
        have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) p
        rw [f.2.2] at hmem
        have hv := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
        exact Signed.ext hv (mem_plainZ_iff.mp (f.1 p).2)
      have h01 := (f.2.1 (show (0 : Fin 2) < 1 by decide)).2.1 1 (hval 0) (hval 1)
      exact absurd h01 (by decide)⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hEmpty), Nat.cast_zero]

/-- Coefficient evaluation of `gf ℚ plainZ` on `Fin 2` with the reversed labeling
`Equiv.swap 0 1`: the coefficient of $x_1 x_2$ equals $1$. -/
theorem gf_plainZ_finTwo_swap_coeff_one :
    MvPowerSeries.coeff (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1)
      (gf ℚ plainZ (Equiv.swap (0 : Fin 2) 1)) = 1 := by
  rw [gf_coeff]
  let f0 : Fin 2 → plainZ := fun p ↦
    if p = 0 then ⟨Signed.pos 1, pos_mem_plainZ 1⟩ else ⟨Signed.pos 2, pos_mem_plainZ 2⟩
  have hf0 : IsZPartition plainZ (Equiv.swap (0 : Fin 2) 1) f0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · exact ⟨by decide, fun _ h1 h2 ↦ absurd (h1.trans h2.symm) (by simp [f0]),
        fun _ h1 _ ↦ absurd h1 (by simp [f0])⟩
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)
  have hw0 : monWeight (fun p ↦ (f0 p).1) =
      Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 := by
    rw [monWeight_def, Fin.sum_univ_two]
    rfl
  have : Unique {f : Fin 2 → plainZ //
      IsZPartition plainZ (Equiv.swap (0 : Fin 2) 1) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1} :=
    { default := ⟨f0, hf0, hw0⟩
      uniq := fun f ↦ Subtype.ext (funext fun p ↦ Subtype.ext (by
        have h1 : monWeight (fun q ↦ (f.1 q).1) 1 = 1 := by
          rw [f.2.2]; simp
        have h2 : monWeight (fun q ↦ (f.1 q).1) 2 = 1 := by
          rw [f.2.2]; simp
        have hle : (f.1 0).1.val ≤ (f.1 1).1.val :=
          Signed.val_le_of_le (f.2.1 (show (0 : Fin 2) < 1 by decide)).1
        have hmem : ∀ q : Fin 2, (f.1 q).1.val = 1 ∨ (f.1 q).1.val = 2 := fun q ↦ by
          have hm := mem_support_monWeight (fun r ↦ (f.1 r).1) q
          rw [f.2.2] at hm
          rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
          · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
        have hv0 : (f.1 0).1.val = 1 := by
          rcases hmem 0 with ha | ha <;> rcases hmem 1 with hb | hb
          · exfalso
            have hc : monWeight (fun q ↦ (f.1 q).1) 1 = 2 := by
              rw [monWeight_apply, Finset.filter_true_of_mem (fun q _ ↦ by
                fin_cases q <;> simp [ha, hb])]
              simp
            omega
          · exact ha
          · exfalso; rw [ha, hb] at hle; exact absurd hle (by decide)
          · exfalso
            have hc : monWeight (fun q ↦ (f.1 q).1) 2 = 2 := by
              rw [monWeight_apply, Finset.filter_true_of_mem (fun q _ ↦ by
                fin_cases q <;> simp [ha, hb])]
              simp
            omega
        have hv1 : (f.1 1).1.val = 2 := by
          rcases hmem 1 with hb | hb
          · exfalso
            have hc : monWeight (fun q ↦ (f.1 q).1) 1 = 2 := by
              rw [monWeight_apply, Finset.filter_true_of_mem (fun q _ ↦ by
                fin_cases q <;> simp [hv0, hb])]
              simp
            omega
          · exact hb
        fin_cases p
        · exact Signed.ext hv0 (mem_plainZ_iff.mp (f.1 0).2)
        · exact Signed.ext hv1 (mem_plainZ_iff.mp (f.1 1).2))) }
  rw [Nat.card_unique, Nat.cast_one]

/-- Coefficient evaluation of `gf ℚ exteriorZ` on `Fin 1`: the coefficient of $x_0$ is $1$
(only $0^+$ is valid, since $0^- \notin \mathcal{Z}_{\mathrm{ext}}$). -/
theorem gf_exteriorZ_finOne_coeff_zero :
    MvPowerSeries.coeff (Finsupp.single (0 : WithTop ℕ) 1)
      (gf ℚ exteriorZ (id : Fin 1 → Fin 1)) = 1 := by
  rw [gf_coeff]
  have : Unique {f : Fin 1 → exteriorZ //
      IsZPartition exteriorZ (id : Fin 1 → Fin 1) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (0 : WithTop ℕ) 1} :=
    { default := ⟨fun _ ↦ ⟨Signed.pos 0, pos_zero_mem_exteriorZ⟩,
        fun x y hxy ↦ absurd hxy (Subsingleton.elim x y ▸ lt_irrefl x),
        by rw [monWeight_def, Fin.sum_univ_one]; rfl⟩
      uniq := fun f ↦ Subtype.ext (funext fun p ↦ Subtype.ext (by
        have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) p
        rw [f.2.2] at hmem
        have hv := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
        have hz := mem_exteriorZ_iff.mp (f.1 p).2
        have hpos : (f.1 p).1.isPos = true := by
          cases hb : (f.1 p).1.isPos
          · exact False.elim (hz.1 (Signed.ext hv hb))
          · rfl
        exact Signed.ext hv hpos)) }
  rw [Nat.card_unique, Nat.cast_one]

/-- Coefficient evaluation of `gf ℚ exteriorZ` on `Fin 1`: the coefficient of $x_1$ is $2$
(both $1^-$ and $1^+$ lie in $\mathcal{Z}_{\mathrm{ext}}$). -/
theorem gf_exteriorZ_finOne_coeff_one :
    MvPowerSeries.coeff (Finsupp.single (1 : WithTop ℕ) 1)
      (gf ℚ exteriorZ (id : Fin 1 → Fin 1)) = 2 := by
  rw [gf_coeff]
  have hmem1 : ∀ b : Bool, (⟨(1 : WithTop ℕ), b⟩ : Signed (WithTop ℕ)) ∈ exteriorZ := fun b ↦ by
    rw [mem_exteriorZ_iff]
    refine ⟨fun h ↦ absurd (congrArg Signed.val h) (by dsimp; decide),
      fun h ↦ absurd (congrArg Signed.val h) (by dsimp; decide)⟩
  let e : {f : Fin 1 → exteriorZ //
      IsZPartition exteriorZ (id : Fin 1 → Fin 1) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (1 : WithTop ℕ) 1} ≃ Bool :=
    { toFun := fun f ↦ (f.1 0).1.isPos
      invFun := fun b ↦
        ⟨fun _ ↦ ⟨⟨1, b⟩, hmem1 b⟩,
         fun x y hxy ↦ absurd hxy (Subsingleton.elim x y ▸ lt_irrefl x),
         by rw [monWeight_def, Fin.sum_univ_one]⟩
      left_inv := fun f ↦ Subtype.ext (funext fun p ↦ Subtype.ext (by
        have hp : p = 0 := Subsingleton.elim p 0
        subst hp
        have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) 0
        rw [f.2.2] at hmem
        have hv := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
        exact Signed.ext hv.symm rfl))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]

/-- Coefficient evaluation of `gf ℚ exteriorZ` on `Fin 1`: the coefficient of $x_\top$ is $1$
(only $\top^-$ is valid, since $\top^+ \notin \mathcal{Z}_{\mathrm{ext}}$). -/
theorem gf_exteriorZ_finOne_coeff_top :
    MvPowerSeries.coeff (Finsupp.single (⊤ : WithTop ℕ) 1)
      (gf ℚ exteriorZ (id : Fin 1 → Fin 1)) = 1 := by
  rw [gf_coeff]
  have : Unique {f : Fin 1 → exteriorZ //
      IsZPartition exteriorZ (id : Fin 1 → Fin 1) f ∧
      monWeight (fun p ↦ (f p).1) = Finsupp.single (⊤ : WithTop ℕ) 1} :=
    { default := ⟨fun _ ↦ ⟨Signed.neg ⊤, neg_top_mem_exteriorZ⟩,
        fun x y hxy ↦ absurd hxy (Subsingleton.elim x y ▸ lt_irrefl x),
        by rw [monWeight_def, Fin.sum_univ_one]; rfl⟩
      uniq := fun f ↦ Subtype.ext (funext fun p ↦ Subtype.ext (by
        have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) p
        rw [f.2.2] at hmem
        have hv := Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
        have hz := mem_exteriorZ_iff.mp (f.1 p).2
        have hneg : (f.1 p).1.isPos = false := by
          cases hb : (f.1 p).1.isPos
          · rfl
          · exact False.elim (hz.2 (Signed.ext hv hb))
        exact Signed.ext hv hneg)) }
  rw [Nat.card_unique, Nat.cast_one]

/-- Coefficient evaluation of `gf ℚ exteriorZ` on `Fin 1`: the constant term $x^0$ is $0$. -/
theorem gf_exteriorZ_finOne_coeff_empty :
    MvPowerSeries.coeff 0 (gf ℚ exteriorZ (id : Fin 1 → Fin 1)) = 0 := by
  rw [gf_coeff]
  have hEmpty : IsEmpty {f : Fin 1 → exteriorZ //
      IsZPartition exteriorZ (id : Fin 1 → Fin 1) f ∧
      monWeight (fun p ↦ (f p).1) = 0} :=
    ⟨fun f ↦ by
      have hmem := mem_support_monWeight (fun q ↦ (f.1 q).1) 0
      rw [f.2.2] at hmem
      simp at hmem⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hEmpty), Nat.cast_zero]

end Witnesses

end PaperLib.PPartition
