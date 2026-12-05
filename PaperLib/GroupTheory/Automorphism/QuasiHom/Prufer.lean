module

public import PaperLib.GroupTheory.Automorphism.QuasiHom.Basic
public import PaperLib.GroupTheory.Torsion.CoHopfian
public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import TauCeti.NumberTheory.Padics.InverseLimit

/-!
# Quasi-Endomorphisms of Prüfer Groups, Prime-Localized Quotients, and $p$-adic Fields

Prime-localized quotients $T_J = \mathbb{Z}[J^{-1}] / \mathbb{Z}$
(`PaperLib.Rat.LocalizedQuotient`), fractional-part representatives and division sections, the
endomorphism ring isomorphism $\mathrm{End}(\mathbb{Z}(p^\infty)) \simeq \mathbb{Z}_p$,
Hermans's quasi-endomorphism ring isomorphism
$\mathrm{QEnd}(\mathbb{Z}(p^\infty)) \simeq \mathbb{Q}_p$, and disjoint-prime quasi-homomorphism
vanishing $\mathrm{QHom}(T_{J_1}, T_{J_2}) = 0$.

## Main definitions

- `PaperLib.Rat.LocalizedQuotient`, `PaperLib.Rat.LocalizedQuotient.mk`,
  `PaperLib.Rat.LocalizedQuotient.pruferAddEquiv`: prime-localized quotient
  $\mathbb{Z}[J^{-1}] / \mathbb{Z}$ and `Rat.PruferGroup p` equivalence.
- `PaperLib.Rat.LocalizedQuotient.fracPart`, `PaperLib.Rat.LocalizedQuotient.divSection`:
  fractional-part representatives and division sections $\sigma_L$.
- `PaperLib.Rat.PruferGroup.endResidue`, `PaperLib.Rat.PruferGroup.endToInverseLimit`,
  `PaperLib.Rat.PruferGroup.inverseLimitToEnd`,
  `PaperLib.Rat.PruferGroup.endRingEquivInverseLimit`,
  `PaperLib.Rat.PruferGroup.endRingEquivPadicInt`:
  $\mathrm{End}(\mathbb{Z}(p^\infty)) \simeq \varprojlim_n \mathbb{Z}/p^n\mathbb{Z}$ and
  $\mathbb{Z}_p$.
- `PaperLib.Rat.PruferGroup.quasiDivP`, `PaperLib.Rat.PruferGroup.padicIntToQuasiEnd`,
  `PaperLib.Rat.PruferGroup.padicDenExp`, `PaperLib.Rat.PruferGroup.padicNum`,
  `PaperLib.Rat.PruferGroup.padicToQuasiEnd`,
  `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic`: Hermans's theorem
  $\mathrm{QEnd}(\mathbb{Z}(p^\infty)) \simeq \mathbb{Q}_p$.

## Main results

- `PaperLib.Rat.LocalizedQuotient.defectSet_divSection_subset`,
  `PaperLib.Rat.LocalizedQuotient.nsmul_comp_divSection`,
  `PaperLib.Rat.LocalizedQuotient.divSection_comp_nsmul_mem_almostZero`,
  `PaperLib.Rat.LocalizedQuotient.isUnit_nsmul_quasiEnd`: division-section coboundary bounds
  and invertibility of $L \cdot 1$ in `PaperLib.QuasiEnd`.
- `PaperLib.Rat.PruferGroup.toQuasiEnd_injective`,
  `PaperLib.Rat.PruferGroup.padicToQuasiEnd_unique`,
  `PaperLib.Rat.PruferGroup.padicToQuasiEnd_surjective`: injectivity of
  $\mathrm{End}(\mathbb{Z}(p^\infty)) \to \mathrm{QEnd}(\mathbb{Z}(p^\infty))$ and uniqueness /
  surjectivity of $\theta_p : \mathbb{Q}_p \to+* \mathrm{QEnd}(\mathbb{Z}(p^\infty))$.
- `PaperLib.QuasiHom.subsingleton_localizedQuotient_of_disjoint`: disjoint-prime vanishing of
  `PaperLib.QuasiHom`.
- `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic_two`,
  `PaperLib.QuasiHom.not_subsingleton_localizedQuotient_singleton_two`: non-vacuity and sharpness
  witnesses.

-:
  - `\label{def:gt-quasihom-prufer-localized-quotient}`: `PaperLib.Rat.LocalizedQuotient`,
    `PaperLib.Rat.LocalizedQuotient.mk`, `PaperLib.Rat.LocalizedQuotient.pruferAddEquiv`,
    `PaperLib.Rat.LocalizedQuotient.fracPart`, `PaperLib.Rat.LocalizedQuotient.divSection`
  - `\label{thm:gt-quasihom-prufer-padic}`:
    `PaperLib.Rat.LocalizedQuotient.defectSet_divSection_subset`,
    `PaperLib.Rat.LocalizedQuotient.nsmul_comp_divSection`,
    `PaperLib.Rat.LocalizedQuotient.divSection_comp_nsmul_mem_almostZero`,
    `PaperLib.Rat.LocalizedQuotient.isUnit_nsmul_quasiEnd`,
    `PaperLib.Rat.PruferGroup.endRingEquivInverseLimit`,
    `PaperLib.Rat.PruferGroup.endRingEquivPadicInt`,
    `PaperLib.Rat.PruferGroup.toQuasiEnd_injective`,
    `PaperLib.Rat.PruferGroup.padicToQuasiEnd`,
    `PaperLib.Rat.PruferGroup.padicToQuasiEnd_unique`,
    `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic`,
    `PaperLib.QuasiHom.subsingleton_localizedQuotient_of_disjoint`,
    `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic_two`,
    `PaperLib.QuasiHom.not_subsingleton_localizedQuotient_singleton_two`

## References

- L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.
- D. M. Arnold, *Finite Rank Torsion Free Abelian Groups and Rings*, Springer-Verlag, Berlin,
  1982, `doi:10.1007/bfb0094245`.
- S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
- N. A'Campo, *A natural construction for the real numbers*, `arXiv:math/0301015` (2003).
- R. D. Arthan, *The Eudoxus real numbers*, `arXiv:math/0405454` (2004).
-/

public section

namespace PaperLib

private lemma submonoid_closure_pos {J : Set ℕ} (hJ : ∀ p ∈ J, p.Prime)
    {L : ℕ} (hL : L ∈ Submonoid.closure J) : 0 < L :=
  Submonoid.closure_induction (fun p hp ↦ (hJ p hp).pos) Nat.one_pos
    (fun _ _ _ _ ha hb ↦ Nat.mul_pos ha hb) hL

private lemma exists_nsmul_eq_zero_of_finite {A : Type*} [AddCommGroup A]
    (P : Submonoid ℕ) (hA : ∀ x : A, ∃ n ∈ P, n • x = 0) {s : Set A} (hs : s.Finite) :
    ∃ N ∈ P, ∀ x ∈ s, N • x = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, P.one_mem, fun _ h ↦ h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, hn₁, ha⟩ := hA a; obtain ⟨n₂, hn₂, hs_kill⟩ := ih
    refine ⟨n₁ * n₂, P.mul_mem hn₁ hn₂, fun y hy ↦ ?_⟩
    rcases hy with rfl | hy
    · rw [mul_nsmul, ha, nsmul_zero]
    · rw [mul_comm, mul_nsmul, hs_kill y hy, nsmul_zero]

private def addMonoidHomOfAlmostHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : ℕ) (f : AlmostHom A B) (hL : ∀ d ∈ f.defectSet, L • d = 0) : A →+ B where
  toFun x := L • f x
  map_zero' := by
    have h0 : L • f 0 - L • f 0 - L • f 0 = 0 := by
      simpa only [add_zero, smul_sub] using hL _ (f.sub_sub_mem_defectSet 0 0)
    rwa [sub_self, zero_sub, neg_eq_zero] at h0
  map_add' x y := by
    have h0 := hL _ (f.sub_sub_mem_defectSet x y)
    rw [smul_sub, smul_sub, sub_eq_zero] at h0
    exact (eq_add_of_sub_eq h0).trans (add_comm _ _)

namespace Rat

open _root_.Rat

/-- The prime-localized torsion quotient group $T_J := \mathbb{Z}[J^{-1}] / \mathbb{Z}$ for a set
$J \subseteq \mathbb{N}$. -/
@[expose]
def LocalizedQuotient (J : Set ℕ) : Type :=
  addSubgroupInvPrimes J ⧸ intSubgroupInInvPrimes J

/-- Definitional unfolding of `PaperLib.Rat.LocalizedQuotient`. -/
theorem localizedQuotient_def (J : Set ℕ) :
    LocalizedQuotient J = (addSubgroupInvPrimes J ⧸ intSubgroupInInvPrimes J) := rfl

namespace LocalizedQuotient

variable {J : Set ℕ}

/-- Additive commutative group structure on `PaperLib.Rat.LocalizedQuotient J`. -/
instance instAddCommGroup (J : Set ℕ) : AddCommGroup (LocalizedQuotient J) :=
  inferInstanceAs (AddCommGroup (addSubgroupInvPrimes J ⧸ intSubgroupInInvPrimes J))

/-- Inhabited instance on `PaperLib.Rat.LocalizedQuotient J` via `0`. -/
instance instInhabited (J : Set ℕ) : Inhabited (LocalizedQuotient J) := ⟨0⟩

/-- The canonical quotient homomorphism $\mathbb{Z}[J^{-1}] \to^+ T_J$. -/
@[expose]
def mk (J : Set ℕ) : addSubgroupInvPrimes J →+ LocalizedQuotient J :=
  QuotientAddGroup.mk' (intSubgroupInInvPrimes J)

/-- Definitional unfolding of `PaperLib.Rat.LocalizedQuotient.mk`. -/
theorem mk_def (J : Set ℕ) : mk J = QuotientAddGroup.mk' (intSubgroupInInvPrimes J) := rfl

/-- `PaperLib.Rat.LocalizedQuotient.mk J` is surjective. -/
theorem mk_surjective (J : Set ℕ) : Function.Surjective (mk J) :=
  QuotientAddGroup.mk'_surjective (intSubgroupInInvPrimes J)

/-- Induction principle for `PaperLib.Rat.LocalizedQuotient J` along `mk J`. -/
@[elab_as_elim] theorem induction_on {P : LocalizedQuotient J → Prop} (x : LocalizedQuotient J)
    (h : ∀ q : addSubgroupInvPrimes J, P (mk J q)) : P x := QuotientAddGroup.induction_on x h

@[simp, grind =] theorem mk_eq_zero_iff {q : addSubgroupInvPrimes J} :
    mk J q = 0 ↔ q ∈ intSubgroupInInvPrimes J := QuotientAddGroup.eq_zero_iff q

/-- Two elements of $\mathbb{Z}[J^{-1}]$ have equal classes in `LocalizedQuotient J` iff their
difference is an integer. -/
theorem mk_eq_iff {q₁ q₂ : addSubgroupInvPrimes J} :
    mk J q₁ = mk J q₂ ↔ q₁ - q₂ ∈ intSubgroupInInvPrimes J := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

@[simp, grind =] theorem ker_mk (J : Set ℕ) : (mk J).ker = intSubgroupInInvPrimes J :=
  QuotientAddGroup.ker_mk' (intSubgroupInInvPrimes J)

/-- Canonical additive group isomorphism `LocalizedQuotient {p} ≃+ PruferGroup p`. -/
@[expose]
def pruferAddEquiv (p : ℕ) : LocalizedQuotient {p} ≃+ PruferGroup p := AddEquiv.refl _

/-- Definitional unfolding of `PaperLib.Rat.LocalizedQuotient.pruferAddEquiv`. -/
theorem pruferAddEquiv_def (p : ℕ) : pruferAddEquiv p = AddEquiv.refl _ := rfl

@[simp] theorem pruferAddEquiv_mk (p : ℕ) (q : addSubgroupInvPrime p) :
    pruferAddEquiv p (mk {p} q) = pruferQuotientMk p q := rfl

@[simp] theorem pruferAddEquiv_symm_mk (p : ℕ) (q : addSubgroupInvPrime p) :
    (pruferAddEquiv p).symm (pruferQuotientMk p q) = mk {p} q := rfl

/-- Fractional parts preserve membership in `Rat.addSubgroupInvPrimes J`. -/
theorem intFract_mem_addSubgroupInvPrimes {q : ℚ} (hq : q ∈ addSubgroupInvPrimes J) :
    Int.fract q ∈ addSubgroupInvPrimes J := by
  rw [mem_addSubgroupInvPrimes] at hq ⊢; rwa [_root_.Rat.den_intFract]

/-- Reciprocals of elements in `Submonoid.closure J` lie in `Rat.addSubgroupInvPrimes J`. -/
theorem inv_natCast_mem_addSubgroupInvPrimes {L : ℕ} (hJ : ∀ p ∈ J, p.Prime)
    (hL : L ∈ Submonoid.closure J) : (L : ℚ)⁻¹ ∈ addSubgroupInvPrimes J := by
  refine Submonoid.closure_induction (fun p hp ↦ ?_) ?_ (fun a b _ _ ha hb ↦ ?_) hL
  · have hmem := inv_natCast_pow_mem_addSubgroupInvPrime (hJ p hp) 1
    rw [pow_one] at hmem; exact addSubgroupInvPrimes_mono (Set.singleton_subset_iff.mpr hp) hmem
  · rw [Nat.cast_one, inv_one]; exact (subringInvPrimes J).one_mem
  · rw [Nat.cast_mul, mul_inv]; exact (subringInvPrimes J).mul_mem ha hb

/-- Dividing an element of `Rat.addSubgroupInvPrimes J` by `L ∈ Submonoid.closure J` stays in
`Rat.addSubgroupInvPrimes J`. -/
theorem div_natCast_mem_addSubgroupInvPrimes {q : ℚ} (hq : q ∈ addSubgroupInvPrimes J)
    {L : ℕ} (hJ : ∀ p ∈ J, p.Prime) (hL : L ∈ Submonoid.closure J) :
    q / (L : ℚ) ∈ addSubgroupInvPrimes J :=
  div_eq_mul_inv q (L : ℚ) ▸
    (subringInvPrimes J).mul_mem hq (inv_natCast_mem_addSubgroupInvPrimes hJ hL)

/-- The canonical fractional-part representative `{x} ∈ [0, 1) ∩ ℤ[J⁻¹]` of a coset
`x ∈ LocalizedQuotient J`. -/
def fracPart (x : LocalizedQuotient J) : addSubgroupInvPrimes J :=
  Quotient.liftOn' x
    (fun q : addSubgroupInvPrimes J ↦ ⟨Int.fract (q : ℚ), intFract_mem_addSubgroupInvPrimes q.2⟩)
    fun a b hab ↦ Subtype.ext <| by
      change Int.fract (a : ℚ) = Int.fract (b : ℚ)
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp <|
        mem_intSubgroupInInvPrimes.mp (QuotientAddGroup.leftRel_apply.mp hab)
      rw [Int.fract_eq_fract]; refine ⟨-z, ?_⟩
      have hz' : (z : ℚ) = -(a : ℚ) + (b : ℚ) := by simpa [zsmul_one] using hz
      push_cast; linarith

/-- Definitional unfolding of `Rat.LocalizedQuotient.fracPart` on `mk J q`. -/
theorem fracPart_def (q : addSubgroupInvPrimes J) :
    fracPart (mk J q) = ⟨Int.fract (q : ℚ), intFract_mem_addSubgroupInvPrimes q.2⟩ := by rfl

@[simp, grind =] theorem coe_fracPart_mk (q : addSubgroupInvPrimes J) :
    (fracPart (mk J q) : ℚ) = Int.fract (q : ℚ) := by rfl

@[simp, grind =] theorem fracPart_zero : fracPart (0 : LocalizedQuotient J) = 0 := by
  ext; rw [← map_zero (mk J), coe_fracPart_mk]; simp

/-- The fractional-part representative `fracPart x` lies in $[0, 1)$, nonnegativity part. -/
theorem fracPart_nonneg (x : LocalizedQuotient J) : 0 ≤ (fracPart x : ℚ) := by
  induction x using induction_on with | _ q => exact Int.fract_nonneg (q : ℚ)

/-- The fractional-part representative `fracPart x` lies strictly below $1$. -/
theorem fracPart_lt_one (x : LocalizedQuotient J) : (fracPart x : ℚ) < 1 := by
  induction x using induction_on with | _ q => exact Int.fract_lt_one (q : ℚ)

@[simp, grind =] theorem mk_fracPart (x : LocalizedQuotient J) : mk J (fracPart x) = x := by
  induction x using induction_on with | _ q =>
  rw [mk_eq_iff, mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-⌊(q : ℚ)⌋, ?_⟩
  change (-⌊(q : ℚ)⌋ : ℚ) * 1 = Int.fract (q : ℚ) - (q : ℚ); rw [mul_one, Int.fract_sub_self]

/-- Uniqueness characterization of `fracPart`: a representative $r \in \mathbb{Z}[J^{-1}]$ equals
`fracPart x` iff $0 \le r < 1$ and `mk J r = x`. -/
theorem fracPart_eq_iff {x : LocalizedQuotient J} {r : addSubgroupInvPrimes J} :
    fracPart x = r ↔ 0 ≤ (r : ℚ) ∧ (r : ℚ) < 1 ∧ mk J r = x :=
  ⟨fun h ↦ h ▸ ⟨fracPart_nonneg x, fracPart_lt_one x, mk_fracPart x⟩, fun ⟨hr0, hr1, hmk⟩ ↦ by
    subst hmk; ext; rw [coe_fracPart_mk, Int.fract_eq_self]; exact ⟨hr0, hr1⟩⟩

/-- Fractional-part additivity dichotomy on `Rat.LocalizedQuotient J`. -/
theorem fracPart_add_eq_or (x y : LocalizedQuotient J) :
    (fracPart (x + y) : ℚ) = (fracPart x : ℚ) + (fracPart y : ℚ) ∨
      (fracPart (x + y) : ℚ) = (fracPart x : ℚ) + (fracPart y : ℚ) - 1 := by
  induction x using induction_on with | _ a =>
  induction y using induction_on with | _ b =>
  rw [← map_add, coe_fracPart_mk, coe_fracPart_mk, coe_fracPart_mk, AddSubgroup.coe_add]
  exact Int.fract_add_eq_or (a : ℚ) (b : ℚ)

/-- Defect formula for `divSection`: coboundary errors lie in $\{0, [-1/L]\}$. -/
theorem divSection_defect_mem (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) (x y : LocalizedQuotient J) :
    mk J ⟨(fracPart (x + y) : ℚ) / (L : ℚ),
        div_natCast_mem_addSubgroupInvPrimes (fracPart (x + y)).2 hJ hL⟩ -
      mk J ⟨(fracPart x : ℚ) / (L : ℚ),
        div_natCast_mem_addSubgroupInvPrimes (fracPart x).2 hJ hL⟩ -
      mk J ⟨(fracPart y : ℚ) / (L : ℚ),
        div_natCast_mem_addSubgroupInvPrimes (fracPart y).2 hJ hL⟩ ∈
      ({0, mk J ⟨-(L : ℚ)⁻¹,
        (addSubgroupInvPrimes J).neg_mem (inv_natCast_mem_addSubgroupInvPrimes hJ hL)⟩} :
        Set (LocalizedQuotient J)) := by
  rcases fracPart_add_eq_or x y with h0 | h1
  · left; rw [← map_sub, ← map_sub, mk_eq_zero_iff, mem_intSubgroupInInvPrimes]
    have hsub : ((((fracPart (x + y) : ℚ) / (L : ℚ)) - ((fracPart x : ℚ) / (L : ℚ)) -
        ((fracPart y : ℚ) / (L : ℚ))) : ℚ) = 0 := by rw [h0]; ring
    simp [hsub]
  · right; rw [Set.mem_singleton_iff, ← map_sub, ← map_sub]; congr 1; ext
    simp only [AddSubgroup.coe_sub]; rw [h1]; ring

/-- For a prime set $J$ and $L \in \langle J \rangle$, the fractional-part division section
$\sigma_L : T_J \to T_J$ sending $x \mapsto [\{x\} / L]$, bundled as an almost-endomorphism. -/
def divSection (hJ : ∀ p ∈ J, p.Prime) {L : ℕ} (hL : L ∈ Submonoid.closure J) :
    AlmostHom (LocalizedQuotient J) (LocalizedQuotient J) where
  toFun x := mk J ⟨(fracPart x : ℚ) / (L : ℚ),
    div_natCast_mem_addSubgroupInvPrimes (fracPart x).2 hJ hL⟩
  finite_defect' := by
    let e := mk J ⟨-(L : ℚ)⁻¹,
      (addSubgroupInvPrimes J).neg_mem (inv_natCast_mem_addSubgroupInvPrimes hJ hL)⟩
    refine ((Set.finite_singleton (0 : LocalizedQuotient J)).insert e).subset ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rcases divSection_defect_mem hJ hL x y with h0 | h1
    · exact Set.mem_insert_of_mem _ h0
    · rw [Set.mem_singleton_iff] at h1; dsimp only; rw [h1]; exact Set.mem_insert _ _

/-- Definitional unfolding of `Rat.LocalizedQuotient.divSection`. -/
theorem divSection_def (hJ : ∀ p ∈ J, p.Prime) {L : ℕ} (hL : L ∈ Submonoid.closure J) :
    ⇑(divSection hJ hL) = fun x : LocalizedQuotient J ↦
      mk J ⟨(fracPart x : ℚ) / (L : ℚ),
        div_natCast_mem_addSubgroupInvPrimes (fracPart x).2 hJ hL⟩ := by rfl

/-- Evaluation formula for `Rat.LocalizedQuotient.divSection`. -/
theorem divSection_apply (hJ : ∀ p ∈ J, p.Prime) {L : ℕ} (hL : L ∈ Submonoid.closure J)
    (x : LocalizedQuotient J) :
    divSection hJ hL x = mk J ⟨(fracPart x : ℚ) / (L : ℚ),
      div_natCast_mem_addSubgroupInvPrimes (fracPart x).2 hJ hL⟩ := by rfl

@[simp] theorem divSection_zero (hJ : ∀ p ∈ J, p.Prime) {L : ℕ} (hL : L ∈ Submonoid.closure J) :
    divSection hJ hL 0 = 0 := by rw [divSection_apply, fracPart_zero]; simp

/-- The coboundary defect set of `divSection hJ hL` is contained in $\{0, [-1/L]\}$. -/
theorem defectSet_divSection_subset (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) :
    (divSection hJ hL).defectSet ⊆
      {0, mk J ⟨-(L : ℚ)⁻¹,
        (addSubgroupInvPrimes J).neg_mem (inv_natCast_mem_addSubgroupInvPrimes hJ hL)⟩} :=
  fun _ ⟨⟨x, y⟩, hx⟩ ↦ hx ▸ divSection_defect_mem hJ hL x y

/-- Right-inverse identity on representatives: $(m_L \circ \sigma_L)(x) = x$. -/
@[simp] theorem nsmul_divSection_apply (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) (x : LocalizedQuotient J) :
    L • divSection hJ hL x = x := by
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (submonoid_closure_pos hJ hL).ne'
  rw [divSection_apply, ← map_nsmul]; conv_rhs => rw [← mk_fracPart x]
  congr 1; ext; simp [nsmul_eq_mul, mul_div_cancel₀ _ hL0]

/-- Right-inverse identity in `AlmostHom`:
`(AddMonoidHom.toAlmostHom (nsmulAddMonoidHom L)).comp (divSection hJ hL) = AlmostHom.id`. -/
@[simp] theorem nsmul_comp_divSection (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) :
    (AddMonoidHom.toAlmostHom (nsmulAddMonoidHom L)).comp (divSection hJ hL) =
      AlmostHom.id (LocalizedQuotient J) := by ext x; simp

/-- Left-inverse identity up to almost-zero error: $\sigma_L \circ m_L - \mathrm{id}$ belongs to
`AlmostZero (LocalizedQuotient J) (LocalizedQuotient J)`. -/
theorem divSection_comp_nsmul_mem_almostZero (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) :
    (divSection hJ hL).comp (AddMonoidHom.toAlmostHom (nsmulAddMonoidHom L)) -
      AlmostHom.id (LocalizedQuotient J) ∈
      AlmostZero (LocalizedQuotient J) (LocalizedQuotient J) := by
  have hLpos : 0 < L := submonoid_closure_pos hJ hL
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  rw [AlmostZero.mem_iff]
  let g : Fin L → LocalizedQuotient J := fun j ↦ mk J ⟨-(j.1 : ℚ) / (L : ℚ),
    div_natCast_mem_addSubgroupInvPrimes (intCast_mem_addSubgroupInvPrimes J (-j.1)) hJ hL⟩
  refine (Set.finite_range g).subset ?_; rintro _ ⟨x, rfl⟩
  let k : ℤ := ⌊(L : ℚ) * (fracPart x : ℚ)⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg L) (fracPart_nonneg x))
  have hkL : k < (L : ℤ) := Int.floor_lt.mpr <| by
    simpa using mul_lt_mul_of_pos_left (fracPart_lt_one x) (Nat.cast_pos.mpr hLpos)
  refine ⟨⟨k.natAbs, by zify; rwa [abs_of_nonneg hk0]⟩, ?_⟩
  have hfrac : (fracPart (L • x) : ℚ) = (L : ℚ) * (fracPart x : ℚ) - (k : ℚ) := by
    conv_lhs => rw [← mk_fracPart x]
    rw [← map_nsmul, coe_fracPart_mk, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, Int.fract]
  have hk_cast : (k.natAbs : ℚ) = (k : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hk0]
  change mk J ⟨-(k.natAbs : ℚ) / (L : ℚ), _⟩ = mk J ⟨(fracPart (L • x) : ℚ) / (L : ℚ), _⟩ - x
  conv_rhs => rhs; rw [← mk_fracPart x]
  rw [← map_sub]; congr 1; ext; simp only [AddSubgroup.coe_sub]; rw [hfrac, hk_cast]
  field_simp; ring

/-- Right-inverse identity in `QuasiEnd`: $(L \cdot 1) \cdot [\sigma_L] = 1$. -/
@[simp] theorem nsmul_mul_mk_divSection (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) :
    (L : QuasiEnd (LocalizedQuotient J)) * QuasiHom.mk (divSection hJ hL) = 1 := by
  rw [← nsmul_one, smul_mul_assoc, one_mul, ← map_nsmul,
    show L • divSection hJ hL = AlmostHom.id _ from by ext x; simp]; rfl

/-- Left-inverse identity in `QuasiEnd`: $[\sigma_L] \cdot (L \cdot 1) = 1$. -/
@[simp] theorem mk_divSection_mul_nsmul (hJ : ∀ p ∈ J, p.Prime) {L : ℕ}
    (hL : L ∈ Submonoid.closure J) :
    (QuasiHom.mk (divSection hJ hL) : QuasiEnd (LocalizedQuotient J)) *
      (L : QuasiEnd (LocalizedQuotient J)) = 1 := by
  rw [← nsmul_one, mul_smul_comm, mul_one, ← one_mul (QuasiHom.mk (divSection hJ hL)),
    ← smul_mul_assoc, nsmul_one, nsmul_mul_mk_divSection]

/-- For every $L \in \langle J \rangle$, $L \cdot 1$ is a unit in `QuasiEnd (LocalizedQuotient J)`
with explicit inverse `QuasiHom.mk (divSection hJ hL)`. -/
theorem isUnit_nsmul_quasiEnd (hJ : ∀ p ∈ J, p.Prime) {L : ℕ} (hL : L ∈ Submonoid.closure J) :
    IsUnit (L : QuasiEnd (LocalizedQuotient J)) :=
  ⟨⟨(L : QuasiEnd (LocalizedQuotient J)), QuasiHom.mk (divSection hJ hL),
    nsmul_mul_mk_divSection hJ hL, mk_divSection_mul_nsmul hJ hL⟩, rfl⟩

end LocalizedQuotient

namespace PruferGroup

section EndPadicInt

/-- Reducing a scalar multiple of `Rat.pruferGen p k` modulo `p ^ k` preserves it. -/
theorem mod_pow_nsmul_pruferGen {p : ℕ} (m k : ℕ) :
    (m % p ^ k) • pruferGen p k = m • pruferGen p k := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ k), add_nsmul, mul_comm, mul_nsmul',
    pow_nsmul_pruferGen, nsmul_zero, add_zero]

variable {p : ℕ} [hp : Fact p.Prime]

private lemma exists_nsmul_pruferGen_of_pow_nsmul_eq_zero' {k : ℕ}
    {x : PruferGroup p} (hx : (p ^ k) • x = 0) :
    ∃ r : Fin (p ^ k), x = r.1 • pruferGen p k := by
  obtain ⟨⟨q, hq⟩, rfl⟩ := pruferQuotientMk_surjective p x
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp <| mem_intSubgroupInInvPrimes.mp <|
    pruferQuotientMk_eq_zero_iff.mp (by rwa [map_nsmul])
  have ha_rat : (a : ℚ) = ((p : ℚ) ^ k) * q := by
    simpa [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using ha
  have hpk0 : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hx_zsmul : pruferQuotientMk p ⟨q, hq⟩ = a • pruferGen p k := by
    rw [pruferGen_of_prime hp.out, ← map_zsmul]; congr 1; ext
    simpa [zsmul_eq_mul] using (by rw [ha_rat, mul_right_comm, mul_inv_cancel₀ hpk0, one_mul] :
      q = (a : ℚ) * ((p : ℚ) ^ k)⁻¹)
  have hr0 : 0 ≤ a % (p ^ k : ℕ) :=
    Int.emod_nonneg a (Nat.cast_ne_zero.mpr (pow_pos hp.out.pos k).ne')
  refine ⟨⟨(a % (p ^ k : ℕ)).natAbs, by
    zify; rw [← Nat.cast_pow, abs_of_nonneg hr0]
    exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (pow_pos hp.out.pos k))⟩, ?_⟩
  change _ = ((a % (p ^ k : ℕ)).natAbs : ℕ) • pruferGen p k
  rw [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg hr0, hx_zsmul]
  conv_lhs => rw [← Int.emod_add_mul_ediv a (p ^ k : ℕ), add_zsmul, mul_comm, mul_zsmul,
    natCast_zsmul, pow_nsmul_pruferGen, zsmul_zero, add_zero]

private lemma zmod_eq_of_nsmul_pruferGen_eq {k a b : ℕ}
    (h : a • pruferGen p k = b • pruferGen p k) : (a : ZMod (p ^ k)) = b := by
  have hsub : ((a : ℤ) - b) • pruferGen p k = 0 := by
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul, h, add_neg_cancel]
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (a : ℤ) - b :=
    (addOrderOf_pruferGen hp.out k) ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
  simpa only [Int.cast_natCast] using
    ((ZMod.intCast_eq_intCast_iff_dvd_sub b a (p ^ k)).mpr hdvd).symm

/-- Existence of the residue modulo $p^k$ representing `φ (Rat.pruferGen p k)`. -/
theorem end_pruferGen_spec (φ : _root_.AddMonoid.End (PruferGroup p)) (k : ℕ) :
    ∃ r : ZMod (p ^ k), φ (pruferGen p k) = r.val • pruferGen p k := by
  have hk : (p ^ k) • φ (pruferGen p k) = 0 := by rw [← map_nsmul, pow_nsmul_pruferGen, map_zero]
  obtain ⟨r, hr⟩ := exists_nsmul_pruferGen_of_pow_nsmul_eq_zero' hk
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  refine ⟨(r.1 : ZMod (p ^ k)), ?_⟩; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt r.2]

/-- The residue modulo $p^k$ determined by `φ (Rat.pruferGen p k)`. -/
noncomputable def endResidue (φ : _root_.AddMonoid.End (PruferGroup p)) (k : ℕ) :
    ZMod (p ^ k) :=
  (end_pruferGen_spec φ k).choose

/-- Characterization of `endResidue`: `(endResidue φ k).val • pruferGen p k = φ (pruferGen p k)`. -/
theorem end_pruferGen_eq_endResidue (φ : _root_.AddMonoid.End (PruferGroup p)) (k : ℕ) :
    φ (pruferGen p k) = (endResidue φ k).val • pruferGen p k := (end_pruferGen_spec φ k).choose_spec

/-- Uniqueness of `endResidue φ k`. -/
theorem endResidue_eq_of_eq {φ : _root_.AddMonoid.End (PruferGroup p)} {k : ℕ} {r : ZMod (p ^ k)}
    (hr : φ (pruferGen p k) = r.val • pruferGen p k) : endResidue φ k = r := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  simpa only [ZMod.natCast_zmod_val] using
    zmod_eq_of_nsmul_pruferGen_eq ((end_pruferGen_eq_endResidue φ k).symm.trans hr)

/-- Transition compatibility of `endResidue φ` across levels $m \le n$. -/
theorem endResidue_compat (φ : _root_.AddMonoid.End (PruferGroup p)) {m n : ℕ} (hmn : m ≤ n) :
    (ZMod.cast (endResidue φ n) : ZMod (p ^ m)) = endResidue φ m := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.out.pos m).ne'⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have : NeZero (p ^ (m + d)) := ⟨(pow_pos hp.out.pos (m + d)).ne'⟩
  have hpow : (p ^ d) • pruferGen p (m + d) = pruferGen p m := pow_nsmul_pruferGen_add hp.out m d
  have hgen : φ (pruferGen p m) = (endResidue φ (m + d)).val • pruferGen p m := by
    calc φ (pruferGen p m) = (p ^ d) • φ (pruferGen p (m + d)) := by rw [← hpow, map_nsmul]
      _ = (endResidue φ (m + d)).val • pruferGen p m := by
          rw [end_pruferGen_eq_endResidue, smul_comm, hpow]
  rw [ZMod.cast_eq_val]
  exact (endResidue_eq_of_eq (p := p) (k := m) (r := ((endResidue φ (m + d)).val : ZMod (p ^ m)))
    (by rw [ZMod.val_natCast, mod_pow_nsmul_pruferGen, hgen])).symm

/-- The inverse-limit residue sequence associated to an endomorphism of `Rat.PruferGroup p`. -/
noncomputable def endToInverseLimit :
    _root_.AddMonoid.End (PruferGroup p) →+* PadicInt.inverseLimit p where
  toFun φ := ⟨fun k ↦ endResidue φ k, PadicInt.mem_inverseLimit_iff.mpr fun _ _ h ↦
    endResidue_compat φ h⟩
  map_one' := by
    ext k; have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
    refine endResidue_eq_of_eq (p := p) ?_
    change pruferGen p k = (1 : ZMod (p ^ k)).val • pruferGen p k
    rw [← Nat.cast_one (R := ZMod (p ^ k)), ZMod.val_natCast, mod_pow_nsmul_pruferGen, one_smul]
  map_mul' φ ψ := by
    ext k; have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
    refine endResidue_eq_of_eq (p := p) ?_
    change φ (ψ (pruferGen p k)) = (endResidue φ k * endResidue ψ k).val • pruferGen p k
    rw [end_pruferGen_eq_endResidue ψ k, map_nsmul, end_pruferGen_eq_endResidue φ k,
      ← mul_nsmul', mul_comm, ZMod.val_mul, mod_pow_nsmul_pruferGen]
  map_zero' := by
    ext k; refine endResidue_eq_of_eq (p := p) ?_
    change (0 : _root_.AddMonoid.End (PruferGroup p)) (pruferGen p k) =
      (0 : ZMod (p ^ k)).val • pruferGen p k; simp
  map_add' φ ψ := by
    ext k; have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
    refine endResidue_eq_of_eq (p := p) ?_
    change φ (pruferGen p k) + ψ (pruferGen p k) =
      (endResidue φ k + endResidue ψ k).val • pruferGen p k
    rw [end_pruferGen_eq_endResidue φ k, end_pruferGen_eq_endResidue ψ k, ← add_nsmul,
      ZMod.val_add, mod_pow_nsmul_pruferGen]

/-- Every inverse-limit family `x ∈ PadicInt.inverseLimit p` yields a compatible $p$-divisible
tower $k \mapsto x_k \cdot g_k$ in `Rat.PruferGroup p`. -/
theorem isPDivisibleTower_inverseLimit_gen (x : PadicInt.inverseLimit p) :
    AddCommGroup.IsPDivisibleTower p (fun k : ℕ ↦ (x.1 k).val • pruferGen p k) := by
  rw [AddCommGroup.isPDivisibleTower_iff]; refine ⟨by simp, fun k ↦ ?_⟩
  have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.out.pos (k + 1)).ne'⟩
  have hcompat : ((x.1 (k + 1)).val : ZMod (p ^ k)) = x.1 k := by
    rw [← ZMod.cast_eq_val]; exact (PadicInt.mem_inverseLimit_iff.mp x.2) (Nat.le_succ k)
  have hval : (x.1 (k + 1)).val % p ^ k = (x.1 k).val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcompat
  rw [smul_comm, p_nsmul_pruferGen_succ hp.out, ← mod_pow_nsmul_pruferGen, hval]

/-- Endomorphism of `Rat.PruferGroup p` constructed from an inverse-limit family
$x \in \varprojlim_n \mathbb{Z}/p^n\mathbb{Z}$ via `Rat.pruferTowerHom`. -/
noncomputable def inverseLimitToEnd (x : PadicInt.inverseLimit p) :
    _root_.AddMonoid.End (PruferGroup p) :=
  pruferTowerHom hp.out (isPDivisibleTower_inverseLimit_gen x)

private lemma inverseLimitToEnd_pruferGen (x : PadicInt.inverseLimit p) (k : ℕ) :
    inverseLimitToEnd x (pruferGen p k) = (x.1 k).val • pruferGen p k := by
  change pruferTowerHom hp.out (isPDivisibleTower_inverseLimit_gen x) (pruferGen p k) = _
  nth_rw 1 [pruferGen_of_prime hp.out, ← pruferStdTower_def hp.out]
  exact pruferTowerHom_pruferStdTower_apply hp.out _ k

/-- Two endomorphisms of `Rat.PruferGroup p` agreeing on all `Rat.pruferGen p k` are equal. -/
theorem end_eq_of_eq_on_pruferGen {φ ψ : _root_.AddMonoid.End (PruferGroup p)}
    (h : ∀ k : ℕ, φ (pruferGen p k) = ψ (pruferGen p k)) : φ = ψ := by
  ext z; obtain ⟨k, hk⟩ := _root_.Rat.PruferGroup.exists_pow_smul_eq_zero hp.out z
  obtain ⟨r, rfl⟩ := exists_nsmul_pruferGen_of_pow_nsmul_eq_zero' hk; rw [map_nsmul, map_nsmul, h k]

/-- The unital ring isomorphism $\mathrm{End}(\mathbb{Z}(p^\infty)) \simeq+* \varprojlim_n
\mathbb{Z}/p^n\mathbb{Z}$ sending $\varphi$ to its action on $([1/p^n])_{n \ge 0}$. -/
noncomputable def endRingEquivInverseLimit :
    _root_.AddMonoid.End (PruferGroup p) ≃+* PadicInt.inverseLimit p where
  __ := endToInverseLimit
  invFun := inverseLimitToEnd
  left_inv φ := end_eq_of_eq_on_pruferGen fun k ↦ by
    change inverseLimitToEnd (endToInverseLimit φ) (pruferGen p k) = φ (pruferGen p k)
    rw [inverseLimitToEnd_pruferGen]; exact (end_pruferGen_eq_endResidue φ k).symm
  right_inv x := by
    ext k; change endResidue (inverseLimitToEnd x) k = x.1 k
    exact endResidue_eq_of_eq (p := p) (inverseLimitToEnd_pruferGen x k)

/-- Definitional unfolding of `PaperLib.Rat.PruferGroup.endRingEquivInverseLimit`. -/
theorem endRingEquivInverseLimit_def :
    (endRingEquivInverseLimit (p := p)).toRingHom = endToInverseLimit := by rfl

@[simp] theorem endRingEquivInverseLimit_symm_pruferGen (x : PadicInt.inverseLimit p) (k : ℕ) :
    (endRingEquivInverseLimit (p := p)).symm x (pruferGen p k) = (x.1 k).val • pruferGen p k :=
  inverseLimitToEnd_pruferGen x k

@[simp] theorem endRingEquivInverseLimit_pruferGen
    (φ : _root_.AddMonoid.End (PruferGroup p)) (k : ℕ) :
    ((endRingEquivInverseLimit (p := p) φ).1 k).val • pruferGen p k = φ (pruferGen p k) :=
  (end_pruferGen_eq_endResidue φ k).symm

/-- Unital ring isomorphism $\mathrm{End}(\mathbb{Z}(p^\infty)) \simeq+* \mathbb{Z}_p$
identifying endomorphisms of the Prüfer $p$-group with the ring of $p$-adic integers. -/
noncomputable def endRingEquivPadicInt : _root_.AddMonoid.End (PruferGroup p) ≃+* ℤ_[p] :=
  endRingEquivInverseLimit.trans (PadicInt.inverseLimitRingEquiv p).symm

/-- Definitional unfolding of `PaperLib.Rat.PruferGroup.endRingEquivPadicInt`. -/
theorem endRingEquivPadicInt_def :
    (endRingEquivPadicInt (p := p)) =
      endRingEquivInverseLimit.trans (PadicInt.inverseLimitRingEquiv p).symm := by rfl

@[simp] theorem endRingEquivPadicInt_symm_pruferGen (α : ℤ_[p]) (k : ℕ) :
    (endRingEquivPadicInt (p := p)).symm α (pruferGen p k) =
      (PadicInt.toZModPow k α).val • pruferGen p k := by
  rw [endRingEquivPadicInt_def, RingEquiv.symm_trans_apply, RingEquiv.symm_symm,
    PadicInt.inverseLimitRingEquiv_apply, endRingEquivInverseLimit_symm_pruferGen,
    PadicInt.toInverseLimit_apply]

@[simp] theorem toZModPow_endRingEquivPadicInt_pruferGen
    (φ : _root_.AddMonoid.End (PruferGroup p)) (k : ℕ) :
    (PadicInt.toZModPow k (endRingEquivPadicInt (p := p) φ)).val • pruferGen p k =
      φ (pruferGen p k) := by
  simpa only [RingEquiv.symm_apply_apply] using
    (endRingEquivPadicInt_symm_pruferGen (endRingEquivPadicInt (p := p) φ) k).symm

end EndPadicInt

section HermansTheorem

variable {p : ℕ} [hp : Fact p.Prime]

/-- The canonical ring homomorphism $\mathrm{End}(\mathbb{Z}(p^\infty)) \to
\mathrm{QEnd}(\mathbb{Z}(p^\infty))$ is injective. -/
theorem toQuasiEnd_injective :
    Function.Injective (AddMonoid.End.toQuasiEnd :
      _root_.AddMonoid.End (PruferGroup p) →+* QuasiEnd (PruferGroup p)) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  have hq : (Set.range (φ : PruferGroup p →+ PruferGroup p)).Finite :=
    QuasiHom.mk_eq_zero_iff.mp (hφ : AddMonoidHom.toQuasiHom (φ : PruferGroup p →+ _) = 0)
  rcases _root_.Rat.PruferGroup.eq_top_or_finite_addSubgroup hp.out φ.range with htop | _
  · have hsurj : Function.Surjective (φ : PruferGroup p →+ PruferGroup p) :=
      _root_.AddMonoidHom.range_eq_top.mp htop
    have : Finite (PruferGroup p) := Set.finite_univ_iff.mp ((Set.range_eq_univ.mpr hsurj) ▸ hq)
    exact (not_finite (PruferGroup p)).elim
  · have : Finite φ.range := Set.finite_coe_iff.mpr hq
    ext x; by_contra hx0
    obtain ⟨z, hz⟩ :=
      _root_.Rat.PruferGroup.divisibleBy_nat hp.out (Nat.card φ.range) Nat.card_pos.ne' x
    have hNz : (Nat.card φ.range) • (⟨φ z, z, rfl⟩ : φ.range) = 0 := card_nsmul_eq_zero'
    have hval : φ ((Nat.card φ.range) • z) = 0 := by
      rw [map_nsmul]; exact congrArg Subtype.val hNz
    rw [hz] at hval; exact hx0 hval

/-- Non-triviality of `PaperLib.QuasiEnd (Rat.PruferGroup p)` for prime `p`. -/
instance instNontrivialQuasiEnd : Nontrivial (QuasiEnd (PruferGroup p)) :=
  ⟨⟨1, 0, fun h ↦ by
    have h10 : (1 : _root_.AddMonoid.End (PruferGroup p)) = 0 :=
      toQuasiEnd_injective (by simpa using h)
    exact pruferGen_one_ne_zero hp.out
      (congrArg (fun φ : _root_.AddMonoid.End (PruferGroup p) ↦ φ (pruferGen p 1)) h10)⟩⟩

/-- The canonical quasi-endomorphism $\sigma_p \in \mathrm{QEnd}(\mathbb{Z}(p^\infty))$ serving
as the two-sided inverse of $p \cdot 1$. -/
noncomputable def quasiDivP : QuasiEnd (PruferGroup p) :=
  AddEquiv.quasiEndRingEquiv (LocalizedQuotient.pruferAddEquiv p)
    (QuasiHom.mk (LocalizedQuotient.divSection
      (fun q hq ↦ by rw [Set.mem_singleton_iff] at hq; exact hq ▸ hp.out)
      (Submonoid.subset_closure (Set.mem_singleton p))))

/-- Definitional unfolding of `PaperLib.Rat.PruferGroup.quasiDivP`. -/
theorem quasiDivP_def :
    (quasiDivP (p := p)) =
      AddEquiv.quasiEndRingEquiv (LocalizedQuotient.pruferAddEquiv p)
        (QuasiHom.mk (LocalizedQuotient.divSection
          (fun q hq ↦ by rw [Set.mem_singleton_iff] at hq; exact hq ▸ hp.out)
          (Submonoid.subset_closure (Set.mem_singleton p)))) := by rfl

@[simp] theorem p_mul_quasiDivP : (p : QuasiEnd (PruferGroup p)) * quasiDivP = 1 := by
  rw [quasiDivP_def,
    ← map_natCast (AddEquiv.quasiEndRingEquiv (LocalizedQuotient.pruferAddEquiv p)) p,
    ← map_mul, LocalizedQuotient.nsmul_mul_mk_divSection, map_one]

@[simp] theorem quasiDivP_mul_p : (quasiDivP (p := p)) * (p : QuasiEnd (PruferGroup p)) = 1 := by
  rw [quasiDivP_def,
    ← map_natCast (AddEquiv.quasiEndRingEquiv (LocalizedQuotient.pruferAddEquiv p)) p,
    ← map_mul, LocalizedQuotient.mk_divSection_mul_nsmul, map_one]

/-- The natural scalar `p` is a unit in `PaperLib.QuasiEnd (Rat.PruferGroup p)`. -/
theorem isUnit_p_quasiEnd : IsUnit (p : QuasiEnd (PruferGroup p)) :=
  ⟨⟨(p : QuasiEnd (PruferGroup p)), quasiDivP, p_mul_quasiDivP, quasiDivP_mul_p⟩, rfl⟩

/-- Canonical unital ring homomorphism $\mathbb{Z}_p \to+* \mathrm{QEnd}(\mathbb{Z}(p^\infty))$
sending $\alpha \in \mathbb{Z}_p$ to $[\varphi_\alpha]$. -/
noncomputable def padicIntToQuasiEnd : ℤ_[p] →+* QuasiEnd (PruferGroup p) :=
  AddMonoid.End.toQuasiEnd.comp (endRingEquivPadicInt (p := p)).symm.toRingHom

/-- Definitional unfolding of `PaperLib.Rat.PruferGroup.padicIntToQuasiEnd`. -/
theorem padicIntToQuasiEnd_def (α : ℤ_[p]) :
    padicIntToQuasiEnd α = AddMonoid.End.toQuasiEnd ((endRingEquivPadicInt (p := p)).symm α) := by
  rfl

@[simp] theorem padicIntToQuasiEnd_endRingEquivPadicInt
    (φ : _root_.AddMonoid.End (PruferGroup p)) :
    padicIntToQuasiEnd (endRingEquivPadicInt (p := p) φ) = AddMonoid.End.toQuasiEnd φ := by
  rw [padicIntToQuasiEnd_def, RingEquiv.symm_apply_apply]

/-- `PaperLib.Rat.PruferGroup.padicIntToQuasiEnd` is injective. -/
theorem padicIntToQuasiEnd_injective : Function.Injective (padicIntToQuasiEnd (p := p)) :=
  toQuasiEnd_injective.comp (endRingEquivPadicInt (p := p)).symm.injective

/-- Centrality of `quasiDivP` in `PaperLib.QuasiEnd (Rat.PruferGroup p)`. -/
theorem commute_quasiDivP (y : QuasiEnd (PruferGroup p)) : Commute (quasiDivP (p := p)) y := by
  have hp_comm : (p : QuasiEnd (PruferGroup p)) * y = y * (p : QuasiEnd (PruferGroup p)) :=
    Nat.cast_commute p y
  dsimp only [Commute, SemiconjBy]
  calc (quasiDivP (p := p)) * y
      = quasiDivP * (y * (p : QuasiEnd (PruferGroup p)) * quasiDivP) := by
          rw [mul_assoc y, p_mul_quasiDivP, mul_one]
    _ = quasiDivP * (p : QuasiEnd (PruferGroup p)) * y * quasiDivP := by
          rw [← hp_comm]; simp only [mul_assoc]
    _ = y * quasiDivP := by rw [quasiDivP_mul_p, one_mul]

/-- Power cancellation identity `quasiDivP ^ k * p ^ k = 1` in
`PaperLib.QuasiEnd (Rat.PruferGroup p)`. -/
theorem quasiDivP_pow_mul_p_pow (k : ℕ) :
    (quasiDivP (p := p)) ^ k * ((p : QuasiEnd (PruferGroup p)) ^ k) = 1 := by
  rw [← (commute_quasiDivP (p : QuasiEnd (PruferGroup p))).mul_pow, quasiDivP_mul_p, one_pow]

private lemma quasiDivP_pow_add_mul_p_pow (a b : ℕ) (y : QuasiEnd (PruferGroup p)) :
    (quasiDivP (p := p)) ^ (a + b) * (y * (p : QuasiEnd (PruferGroup p)) ^ b) =
      (quasiDivP (p := p)) ^ a * y := by
  rw [pow_add, mul_assoc (quasiDivP ^ a), ← mul_assoc (quasiDivP ^ b) y,
    (commute_quasiDivP y).pow_left b, mul_assoc y, ← mul_assoc (quasiDivP ^ a) y,
    quasiDivP_pow_mul_p_pow, mul_one]

/-- Nonnegative exponent clearing the $p$-adic denominator of $x \in \mathbb{Q}_p$. -/
noncomputable def padicDenExp (x : ℚ_[p]) : ℕ := (max (-x.valuation) 0).natAbs

/-- Clearing the $p$-adic denominator by `p ^ padicDenExp x` produces a $p$-adic integer. -/
theorem padicDenExp_spec (x : ℚ_[p]) : ‖x * (p : ℚ_[p]) ^ padicDenExp x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Padic.norm_le_one_iff_val_nonneg,
      Padic.valuation_mul hx (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
      Padic.valuation_pow, Padic.valuation_p, mul_one]
    have hcoe : (padicDenExp x : ℤ) = max (-x.valuation) 0 := by
      dsimp only [padicDenExp]; rw [Int.natCast_natAbs, abs_of_nonneg (le_max_right _ _)]
    linarith [le_max_left (-x.valuation) 0]

/-- The $p$-adic integer numerator `x * p ^ padicDenExp x` of $x \in \mathbb{Q}_p$. -/
noncomputable def padicNum (x : ℚ_[p]) : ℤ_[p] :=
  Padic.lift (x * (p : ℚ_[p]) ^ padicDenExp x) (padicDenExp_spec x)

private lemma mul_pow_padicDenExp_eq_padicNum (x : ℚ_[p]) :
    x * (p : ℚ_[p]) ^ padicDenExp x = (padicNum x : ℚ_[p]) := rfl

private lemma padicToQuasiEnd_well_defined {k₁ k₂ : ℕ} {a₁ a₂ : ℤ_[p]} {x : ℚ_[p]}
    (h₁ : x * (p : ℚ_[p]) ^ k₁ = a₁) (h₂ : x * (p : ℚ_[p]) ^ k₂ = a₂) :
    (quasiDivP (p := p)) ^ k₁ * padicIntToQuasiEnd a₁ =
      (quasiDivP (p := p)) ^ k₂ * padicIntToQuasiEnd a₂ := by
  have hz : a₁ * (p : ℤ_[p]) ^ k₂ = a₂ * (p : ℤ_[p]) ^ k₁ :=
    PadicInt.ext (by push_cast; rw [← h₁, ← h₂]; ring)
  have hq := congrArg (padicIntToQuasiEnd (p := p)) hz
  simp only [map_mul, map_pow, map_natCast] at hq
  have h1 := congrArg (fun z ↦ (quasiDivP (p := p)) ^ (k₁ + k₂) * z) hq
  change (quasiDivP (p := p)) ^ (k₁ + k₂) * _ = (quasiDivP (p := p)) ^ (k₁ + k₂) * _ at h1
  rwa [quasiDivP_pow_add_mul_p_pow k₁ k₂, add_comm k₁ k₂,
    quasiDivP_pow_add_mul_p_pow k₂ k₁] at h1

/-- Hermans's canonical unital ring homomorphism
$\theta_p : \mathbb{Q}_p \to+* \mathrm{QEnd}(\mathbb{Z}(p^\infty))$ extending
`padicIntToQuasiEnd` by clearing $p$-power denominators. -/
noncomputable def padicToQuasiEnd : ℚ_[p] →+* QuasiEnd (PruferGroup p) where
  toFun x := (quasiDivP (p := p)) ^ padicDenExp x * padicIntToQuasiEnd (padicNum x)
  map_one' := by
    simpa using padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum (1 : ℚ_[p]))
      (show (1 : ℚ_[p]) * (p : ℚ_[p]) ^ 0 = ((1 : ℤ_[p]) : ℚ_[p]) by simp)
  map_zero' := by
    simpa using padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum (0 : ℚ_[p]))
      (show (0 : ℚ_[p]) * (p : ℚ_[p]) ^ 0 = ((0 : ℤ_[p]) : ℚ_[p]) by simp)
  map_add' x y := by
    have hxy : (x + y) * (p : ℚ_[p]) ^ (padicDenExp x + padicDenExp y) =
        ((padicNum x * (p : ℤ_[p]) ^ padicDenExp y +
          padicNum y * (p : ℤ_[p]) ^ padicDenExp x : ℤ_[p]) : ℚ_[p]) := by
      push_cast; rw [← mul_pow_padicDenExp_eq_padicNum x, ← mul_pow_padicDenExp_eq_padicNum y,
        pow_add]; ring
    rw [padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum (x + y)) hxy]
    simp only [map_add, map_mul, map_pow, map_natCast, mul_add]
    rw [quasiDivP_pow_add_mul_p_pow (padicDenExp x) (padicDenExp y),
      add_comm (padicDenExp x) (padicDenExp y),
      quasiDivP_pow_add_mul_p_pow (padicDenExp y) (padicDenExp x)]
  map_mul' x y := by
    have hxy : (x * y) * (p : ℚ_[p]) ^ (padicDenExp x + padicDenExp y) =
        ((padicNum x * padicNum y : ℤ_[p]) : ℚ_[p]) := by
      push_cast; rw [← mul_pow_padicDenExp_eq_padicNum x, ← mul_pow_padicDenExp_eq_padicNum y,
        pow_add]; ring
    rw [padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum (x * y)) hxy,
      map_mul, pow_add, mul_assoc (quasiDivP ^ padicDenExp x),
      ← mul_assoc (quasiDivP ^ padicDenExp y),
      (commute_quasiDivP (padicIntToQuasiEnd (padicNum x))).pow_left (padicDenExp y),
      mul_assoc (padicIntToQuasiEnd (padicNum x)), ← mul_assoc (quasiDivP ^ padicDenExp x)]

/-- Definitional evaluation formula for `PaperLib.Rat.PruferGroup.padicToQuasiEnd`. -/
theorem padicToQuasiEnd_def (x : ℚ_[p]) :
    padicToQuasiEnd x =
      (quasiDivP (p := p)) ^ padicDenExp x * padicIntToQuasiEnd (padicNum x) := by rfl

@[simp] theorem padicToQuasiEnd_padicInt (α : ℤ_[p]) :
    padicToQuasiEnd (α : ℚ_[p]) = padicIntToQuasiEnd α := by
  rw [padicToQuasiEnd_def]
  simpa using padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum (α : ℚ_[p]))
    (show (α : ℚ_[p]) * (p : ℚ_[p]) ^ 0 = α by simp)

/-- Evaluation of `padicToQuasiEnd` on `endRingEquivPadicInt φ`. -/
theorem padicToQuasiEnd_endRingEquivPadicInt (φ : _root_.AddMonoid.End (PruferGroup p)) :
    padicToQuasiEnd ((endRingEquivPadicInt (p := p) φ : ℤ_[p]) : ℚ_[p]) =
      AddMonoid.End.toQuasiEnd φ := by simp

@[simp] theorem padicToQuasiEnd_inv_p : padicToQuasiEnd ((p : ℚ_[p])⁻¹) = quasiDivP := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := (Nat.cast_ne_zero (R := ℚ_[p])).mpr hp.out.ne_zero
  rw [padicToQuasiEnd_def]
  simpa using padicToQuasiEnd_well_defined (mul_pow_padicDenExp_eq_padicNum ((p : ℚ_[p])⁻¹))
    (show (p : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ 1 = ((1 : ℤ_[p]) : ℚ_[p]) by
      rw [pow_one, inv_mul_cancel₀ hp0, PadicInt.coe_one])

/-- Uniqueness of the ring homomorphism extending
$\mathbb{Z}_p \to \mathrm{QEnd}(\mathbb{Z}(p^\infty))$ to $\mathbb{Q}_p$. -/
theorem padicToQuasiEnd_unique {ψ : ℚ_[p] →+* QuasiEnd (PruferGroup p)}
    (hψ : ∀ α : ℤ_[p], ψ (α : ℚ_[p]) = padicIntToQuasiEnd α) : ψ = padicToQuasiEnd := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := (Nat.cast_ne_zero (R := ℚ_[p])).mpr hp.out.ne_zero
  have hinv : ψ ((p : ℚ_[p])⁻¹) = quasiDivP := by
    have hp_mul : ψ ((p : ℚ_[p])⁻¹) * (p : QuasiEnd (PruferGroup p)) = 1 := by
      rw [← map_natCast ψ p, ← map_mul, inv_mul_cancel₀ hp0, map_one]
    rw [← one_mul quasiDivP, ← hp_mul, mul_assoc, p_mul_quasiDivP, mul_one]
  ext x
  have hx : x = ((p : ℚ_[p])⁻¹) ^ padicDenExp x * (padicNum x : ℚ_[p]) := by
    rw [← mul_pow_padicDenExp_eq_padicNum, inv_pow, ← mul_assoc, mul_comm _ x, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hp0), mul_one]
  conv_lhs => rw [hx, map_mul, map_pow, hinv, hψ]
  rfl

/-- Surjectivity of `PaperLib.Rat.PruferGroup.padicToQuasiEnd`. -/
theorem padicToQuasiEnd_surjective : Function.Surjective (padicToQuasiEnd (p := p)) := by
  intro q; induction q using QuasiHom.induction_on with | _ f
  have hpow : ∀ x : PruferGroup p, ∃ n ∈ Submonoid.powers p, n • x = 0 := fun x ↦ by
    obtain ⟨k, hk⟩ := _root_.Rat.PruferGroup.exists_pow_smul_eq_zero hp.out x
    exact ⟨p ^ k, ⟨k, rfl⟩, hk⟩
  obtain ⟨N, ⟨k, rfl⟩, hk⟩ :=
    exists_nsmul_eq_zero_of_finite (Submonoid.powers p) hpow f.finite_defect
  let g : _root_.AddMonoid.End (PruferGroup p) := addMonoidHomOfAlmostHom (p ^ k) f hk
  have hg_eq : AddMonoid.End.toQuasiEnd g =
      ((p ^ k : ℕ) : QuasiEnd (PruferGroup p)) * QuasiHom.mk f := by
    rw [← nsmul_one, smul_mul_assoc, one_mul, ← map_nsmul, AddMonoid.End.toQuasiEnd_def]; rfl
  refine ⟨((p : ℚ_[p])⁻¹ ^ k) * (endRingEquivPadicInt g : ℚ_[p]), ?_⟩
  rw [map_mul, map_pow, padicToQuasiEnd_inv_p, padicToQuasiEnd_endRingEquivPadicInt, hg_eq,
    ← mul_assoc, Nat.cast_pow, quasiDivP_pow_mul_p_pow, one_mul]

/-- **Hermans's Theorem**: for every prime $p$, the quasi-endomorphism ring
$\mathrm{QEnd}(\mathbb{Z}(p^\infty))$ is canonically isomorphic as a unital ring to
$\mathbb{Q}_p$. -/
noncomputable def quasiEndRingEquivPadic : QuasiEnd (PruferGroup p) ≃+* ℚ_[p] :=
  (RingEquiv.ofBijective padicToQuasiEnd
    ⟨RingHom.injective (padicToQuasiEnd (p := p)), padicToQuasiEnd_surjective⟩).symm

/-- Definitional characterization of `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic.symm`. -/
theorem quasiEndRingEquivPadic_symm_eq :
    (quasiEndRingEquivPadic (p := p)).symm.toRingHom = padicToQuasiEnd := by rfl

@[simp] theorem quasiEndRingEquivPadic_symm_apply (x : ℚ_[p]) :
    (quasiEndRingEquivPadic (p := p)).symm x = padicToQuasiEnd x := by rfl

@[simp] theorem quasiEndRingEquivPadic_toQuasiEnd (φ : _root_.AddMonoid.End (PruferGroup p)) :
    quasiEndRingEquivPadic (p := p) (AddMonoid.End.toQuasiEnd φ) =
      (endRingEquivPadicInt (p := p) φ : ℚ_[p]) := by
  have h := congrArg (quasiEndRingEquivPadic (p := p))
    (padicToQuasiEnd_endRingEquivPadicInt (p := p) φ).symm
  simpa only [← quasiEndRingEquivPadic_symm_apply, RingEquiv.apply_symm_apply] using h

@[simp] theorem quasiEndRingEquivPadic_quasiDivP :
    quasiEndRingEquivPadic (p := p) quasiDivP = (p : ℚ_[p])⁻¹ := by
  simpa only [← quasiEndRingEquivPadic_symm_apply, RingEquiv.apply_symm_apply] using
    congrArg (quasiEndRingEquivPadic (p := p)) (padicToQuasiEnd_inv_p (p := p)).symm

end HermansTheorem

end PruferGroup

end Rat

namespace QuasiHom

private lemma localizedQuotient_exists_closure_nsmul_eq_zero {J : Set ℕ}
    (x : Rat.LocalizedQuotient J) : ∃ L ∈ Submonoid.closure J, L • x = 0 := by
  induction x using Rat.LocalizedQuotient.induction_on with | _ q =>
  refine ⟨(q : ℚ).den, ?_, ?_⟩
  · have hden : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p ∈ J) → n ∈ Submonoid.closure J := by
      intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn0 hdiv; by_cases hn1 : n = 1
      · exact hn1 ▸ Submonoid.one_mem _
      · obtain ⟨p, hp, ⟨m, rfl⟩⟩ := Nat.exists_prime_and_dvd hn1
        have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [hm, mul_zero])
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (hdiv p hp (dvd_mul_right p m)))
          (ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hm0
            fun r hr hrdvd ↦ hdiv r hr (dvd_mul_of_dvd_right hrdvd p))
    exact hden (q : ℚ).den (q : ℚ).den_nz (_root_.Rat.mem_addSubgroupInvPrimes.mp q.2)
  · rw [← map_nsmul, Rat.LocalizedQuotient.mk_eq_zero_iff, _root_.Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨(q : ℚ).num, by rw [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, mul_comm,
      _root_.Rat.mul_den_eq_num]⟩

private lemma localizedQuotient_torsion_finite {J : Set ℕ} {L : ℕ} (hL : 0 < L) :
    ({x : Rat.LocalizedQuotient J | L • x = 0} : Set (Rat.LocalizedQuotient J)).Finite := by
  have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hex : ∀ x : {x : Rat.LocalizedQuotient J // L • x = 0},
      ∃ j : Fin L, (Rat.LocalizedQuotient.fracPart x.1 : ℚ) = (j.1 : ℚ) / (L : ℚ) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp <|
      _root_.Rat.mem_intSubgroupInInvPrimes.mp <|
      Rat.LocalizedQuotient.mk_eq_zero_iff.mp
        (by rw [map_nsmul, Rat.LocalizedQuotient.mk_fracPart, hx] :
          Rat.LocalizedQuotient.mk J (L • Rat.LocalizedQuotient.fracPart x) = 0)
    have hkq : (k : ℚ) = (L : ℚ) * (Rat.LocalizedQuotient.fracPart x : ℚ) := by
      simpa [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using hk
    have hk0 : 0 ≤ k := by
      exact_mod_cast (hkq.symm ▸
        mul_nonneg (Nat.cast_nonneg L) (Rat.LocalizedQuotient.fracPart_nonneg x))
    have hkL : k < (L : ℤ) := by
      exact_mod_cast (show (k : ℚ) < (L : ℚ) by
        rw [hkq]; simpa using mul_lt_mul_of_pos_left
          (Rat.LocalizedQuotient.fracPart_lt_one x) (Nat.cast_pos.mpr hL))
    refine ⟨⟨k.natAbs, by zify; rwa [abs_of_nonneg hk0]⟩, ?_⟩
    have hk_nat : (k.natAbs : ℚ) = (k : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hk0]
    change (Rat.LocalizedQuotient.fracPart x : ℚ) = (k.natAbs : ℚ) / (L : ℚ)
    rw [hk_nat, hkq, mul_div_cancel_left₀ _ hL0]
  choose φ hφ using hex
  exact Set.finite_coe_iff.mp <| Finite.of_injective φ fun x y hxy ↦ Subtype.ext <| by
    have hfrac : Rat.LocalizedQuotient.fracPart x.1 = Rat.LocalizedQuotient.fracPart y.1 := by
      ext; rw [hφ x, hφ y, hxy]
    rw [← Rat.LocalizedQuotient.mk_fracPart x.1, ← Rat.LocalizedQuotient.mk_fracPart y.1, hfrac]

/-- **Disjoint-prime vanishing**: for any two disjoint prime sets $J_1, J_2 \subseteq \mathbb{N}$,
`PaperLib.QuasiHom (PaperLib.Rat.LocalizedQuotient J₁) (PaperLib.Rat.LocalizedQuotient J₂)` is
subsingleton. -/
theorem subsingleton_localizedQuotient_of_disjoint {J₁ J₂ : Set ℕ}
    (hJ₁ : ∀ p ∈ J₁, p.Prime) (hJ₂ : ∀ q ∈ J₂, q.Prime) (hdisj : Disjoint J₁ J₂) :
    Subsingleton (QuasiHom (Rat.LocalizedQuotient J₁) (Rat.LocalizedQuotient J₂)) := by
  refine ⟨fun u v ↦ ?_⟩
  suffices hzero : ∀ w : QuasiHom (Rat.LocalizedQuotient J₁) (Rat.LocalizedQuotient J₂), w = 0 by
    exact (hzero u).trans (hzero v).symm
  intro w; induction w using QuasiHom.induction_on with | _ f
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff]
  obtain ⟨L, hL_mem, hL_kill⟩ := exists_nsmul_eq_zero_of_finite (Submonoid.closure J₂)
    localizedQuotient_exists_closure_nsmul_eq_zero f.finite_defect
  let g : Rat.LocalizedQuotient J₁ →+ Rat.LocalizedQuotient J₂ :=
    addMonoidHomOfAlmostHom L f hL_kill
  have hcop : ∀ n ∈ Submonoid.closure J₁, ∀ m ∈ Submonoid.closure J₂, Nat.Coprime n m := by
    intro n hn m hm
    induction hn using Submonoid.closure_induction with
    | mem p hp => induction hm using Submonoid.closure_induction with
      | mem q hq => exact (Nat.coprime_primes (hJ₁ p hp) (hJ₂ q hq)).mpr fun e ↦
          hdisj.le_bot ⟨hp, e ▸ hq⟩
      | one => exact Nat.coprime_one_right p
      | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | one => exact Nat.coprime_one_left m
    | mul _ _ _ _ ha hb => exact ha.mul_left hb
  have hg_zero : ∀ x : Rat.LocalizedQuotient J₁, g x = 0 := fun x ↦ by
    obtain ⟨n, hn, hnx⟩ := localizedQuotient_exists_closure_nsmul_eq_zero x
    obtain ⟨m, hm, hmg⟩ := localizedQuotient_exists_closure_nsmul_eq_zero (g x)
    have hng : n • g x = 0 := by rw [← map_nsmul, hnx, map_zero]
    obtain ⟨a, b, hab⟩ := (hcop n hn m hm).isCoprime
    calc g x = (a * (n : ℤ) + b * (m : ℤ)) • g x := by rw [hab, one_zsmul]
      _ = a • (n • g x) + b • (m • g x) := by simp only [add_zsmul, mul_zsmul, natCast_zsmul]
      _ = 0 := by simp only [hng, hmg, zsmul_zero, add_zero]
  refine (localizedQuotient_torsion_finite (J := J₂) (submonoid_closure_pos hJ₂ hL_mem)).subset ?_
  rintro _ ⟨x, rfl⟩; exact hg_zero x

end QuasiHom

section Witnesses

/-- Non-vacuity witness: `PaperLib.Rat.PruferGroup.quasiEndRingEquivPadic` identifies
$\mathrm{QEnd}(\mathbb{Z}(2^\infty))$ with $\mathbb{Q}_2$, which is nontrivial. -/
theorem Rat.PruferGroup.quasiEndRingEquivPadic_two :
    Nonempty (QuasiEnd (_root_.Rat.PruferGroup 2) ≃+* ℚ_[2]) ∧
      Nontrivial (QuasiEnd (_root_.Rat.PruferGroup 2)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨⟨Rat.PruferGroup.quasiEndRingEquivPadic⟩, inferInstance⟩

/-- Sharpness witness: dropping disjointness allows nontrivial quasi-homomorphisms, e.g.
`PaperLib.QuasiHom (PaperLib.Rat.LocalizedQuotient {2}) (PaperLib.Rat.LocalizedQuotient {2})`
is not subsingleton. -/
theorem QuasiHom.not_subsingleton_localizedQuotient_singleton_two :
    ¬ Subsingleton (QuasiHom (Rat.LocalizedQuotient {2}) (Rat.LocalizedQuotient {2})) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial (QuasiEnd (Rat.LocalizedQuotient {2})) :=
    (AddEquiv.quasiEndRingEquiv (Rat.LocalizedQuotient.pruferAddEquiv 2)).toEquiv.nontrivial
  exact not_subsingleton_iff_nontrivial.mpr hnt

end Witnesses

end PaperLib
