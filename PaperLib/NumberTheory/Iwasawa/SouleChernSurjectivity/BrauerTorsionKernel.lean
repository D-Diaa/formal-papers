/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Algebra.AddCircle
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.GroupTheory.Coset.Card

/-!
# The $S$-Unramified Brauer Subgroup and $m$-Torsion Étale $H^2$ of $\mathcal{O}_{K, S}$

Let $K$ be a number field and let $S$ be a finite set of finite places of $K$, represented as
height-one primes of $\mathcal{O}_K$. For $m \ge 1$, the Kummer exact sequence identifies the
unramified-outside-$S$ degree-two Galois cohomology group
$H^2_S(K, \mu_m) \subseteq H^2(G_K, \mu_m)$ with the $m$-torsion $\mathrm{Br}_S(K)[m]$ of the
$S$-unramified global Brauer subgroup $\mathrm{Br}_S(K) \subseteq \mathrm{Br}(K)$.

Using the Albert–Brauer–Hasse–Noether exact sequence (`brLocalization_injective`,
`exists_br_of_sum_eq_zero`, `sumLocalInv_brLocalization_eq_zero`) and the Kummer–Brauer isomorphism
(`TauCeti.h2KummerToUnits`), this module proves:
* **Archimedean odd-torsion vanishing**: for odd $m$, every $m$-torsion class in $\mathrm{Br}(K)$
  has zero local invariant at every infinite place of $K$.
* **Exact Hasse–Brauer–Noether hyperplane isomorphism**: for odd $m$ (or totally complex $K$),
  $H^2_S(K, \mu_m) \simeq_+ \mathrm{Br}_S(K)[m]$ is canonically isomorphic via finite local
  invariants on $S$ to $\{f : S \to (\mathbb{Q}/\mathbb{Z})[m] \mid \sum_{v \in S} f(v) = 0\}$, and
  to $(\mathbb{Z}/m\mathbb{Z})^{\lvert S \rvert - 1}$ when $S$ is nonempty.
* **Unconditional finiteness**: $\mathrm{Br}_S(K)[m]$ and $H^2_S(K, \mu_m)$ are finite for all
  $m \neq 0$ (even or odd).
* **Exact cardinality, single-place vanishing, and transition surjectivity**: for odd $m$, both
  groups vanish when $\lvert S \rvert \le 1$, have cardinality $m^{\lvert S \rvert - 1}$ when $S$ is
  nonempty, and have surjective multiplication transition maps $(m / d) \cdot -$ for $d \mid m$.
* **Concrete $\mathbb{Q}$ witnesses and $\ell = 2$ sharpness**: an explicit non-zero cubic class in
  $\mathrm{Br}_{\{v_3, v_5\}}(\mathbb{Q})[3]$ of order $3$, vanishing of
  $H^2_{\{v_\ell\}}(\mathbb{Q}, \mu_{\ell^n})$ for every odd prime $\ell \neq 2$, the non-zero
  Hamilton-quaternion class $q_2 \in \mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2]$, and the exact criterion
  $\mathrm{Br}_{\{v_0\}}(K)[m] = 0 \iff \mathrm{Odd}(m) \vee \text{$K$ totally complex}$.

## Main declarations

* `EtaleCohomology.SouleChernSurjectivity.unramifiedOutsideBrauer`,
  `EtaleCohomology.SouleChernSurjectivity.sBrauerTorsion`,
  `EtaleCohomology.SouleChernSurjectivity.unramifiedOutsideH2Kummer`,
  `EtaleCohomology.SouleChernSurjectivity.unramifiedOutsideH2KummerEquiv`.
* `EtaleCohomology.SouleChernSurjectivity.infiniteInvAt_eq_zero_of_odd_torsion`,
  `EtaleCohomology.SouleChernSurjectivity.sBrauerTorsionEquivZeroSumOfOdd`,
  `EtaleCohomology.SouleChernSurjectivity.unramifiedOutsideH2KummerEquivZeroSumOfOdd`,
  `EtaleCohomology.SouleChernSurjectivity.sBrauerTorsionEquivFinZModOfOdd`.
* `EtaleCohomology.SouleChernSurjectivity.finite_sBrauerTorsion`,
  `EtaleCohomology.SouleChernSurjectivity.finite_unramifiedOutsideH2Kummer`,
  `EtaleCohomology.SouleChernSurjectivity.subsingleton_sBrauerTorsion_of_card_le_one_of_odd`,
  `EtaleCohomology.SouleChernSurjectivity.natCard_sBrauerTorsion_of_nonempty_of_odd`,
  `EtaleCohomology.SouleChernSurjectivity.sBrauerTorsionTransition_surjective_of_odd`.
* `sBrauerRatCubicWitness`,
  `subsingleton_unramifiedOutsideH2Kummer_rat_singleton_odd_prime_pow`,
  `sBrauerRatHamiltonClass`, `subsingleton_sBrauerTorsion_singleton_iff`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274,
  §3.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295, §II.2 and §III.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
  Chapter VIII, §1 and §3.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped NumberField

/-- The absolute Galois group of a field is locally compact under the Krull topology. -/
local instance instLocallyCompactSpaceAbsoluteGaloisGroup {F : Type*} [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-! ### Zero-sum $m$-torsion hyperplane algebra on finite sets -/

section ZeroSumHyperplane

/-- The zero-sum hyperplane subgroup of functions on a finite set `S` into `A`. -/
@[expose]
def sBrauerZeroSumPi {ι : Type*} (S : Finset ι) (A : Type*) [AddCommGroup A] :
    AddSubgroup (S → A) where
  carrier := {f | ∑ v : S, f v = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' {f g} hf hg := by
    change ∑ v : S, (f v + g v) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  neg_mem' {f} hf := by
    change ∑ v : S, -f v = 0
    rw [Finset.sum_neg_distrib, hf, neg_zero]

@[simp]
theorem mem_sBrauerZeroSumPi_iff {ι : Type*} {S : Finset ι} {A : Type*} [AddCommGroup A]
    {f : S → A} :
    f ∈ sBrauerZeroSumPi S A ↔ ∑ v : S, f v = 0 :=
  Iff.rfl

/-- Functoriality of `sBrauerZeroSumPi S` along an additive equivalence `A ≃+ B`. -/
@[expose]
def sBrauerZeroSumPiCongr {ι : Type*} (S : Finset ι) {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) :
    sBrauerZeroSumPi S A ≃+ sBrauerZeroSumPi S B where
  toFun f := ⟨fun v ↦ e (f.1 v), by
    rw [mem_sBrauerZeroSumPi_iff, ← map_sum e, f.2, map_zero]⟩
  invFun g := ⟨fun v ↦ e.symm (g.1 v), by
    rw [mem_sBrauerZeroSumPi_iff, ← map_sum e.symm, g.2, map_zero]⟩
  left_inv f := Subtype.ext (funext fun v ↦ e.symm_apply_apply (f.1 v))
  right_inv g := Subtype.ext (funext fun v ↦ e.apply_symm_apply (g.1 v))
  map_add' f g := Subtype.ext (funext fun v ↦ map_add e (f.1 v) (g.1 v))

/-- When `S.card ≤ 1`, every zero-sum tuple on `S` vanishes. -/
theorem subsingleton_sBrauerZeroSumPi_of_card_le_one {ι : Type*} {S : Finset ι}
    (hS : S.card ≤ 1) (A : Type*) [AddCommGroup A] :
    Subsingleton (sBrauerZeroSumPi S A) := by
  refine ⟨fun f g ↦ Subtype.ext (funext fun u ↦ ?_)⟩
  have hsub : Subsingleton S := by
    rw [Finset.card_le_one] at hS
    exact ⟨fun a b ↦ Subtype.ext (hS a.1 a.2 b.1 b.2)⟩
  have hfu : f.1 u = 0 := by
    have hsum : ∑ v : S, f.1 v = 0 := f.2
    rwa [Fintype.sum_subsingleton f.1 u] at hsum
  have hgu : g.1 u = 0 := by
    have hsum : ∑ v : S, g.1 v = 0 := g.2
    rwa [Fintype.sum_subsingleton g.1 u] at hsum
  rw [hfu, hgu]

private lemma sBrauer_sum_erase_coe {ι : Type*} [DecidableEq ι] {S : Finset ι} {v₀ : ι}
    (hv₀ : v₀ ∈ S) {A : Type*} [AddCommGroup A] (h : S → A) :
    ∑ v ∈ Finset.univ.erase (⟨v₀, hv₀⟩ : S), h v =
      ∑ w : S.erase v₀, h ⟨w.1, Finset.mem_of_mem_erase w.2⟩ := by
  refine Finset.sum_bij (fun v hv ↦ ⟨v.1, Finset.mem_erase.mpr ⟨?_, v.2⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ heq ↦ Subtype.ext (congrArg (Subtype.val : S.erase v₀ → ι) heq))
    (fun w _ ↦ ⟨⟨w.1, Finset.mem_of_mem_erase w.2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
  · intro hv0
    exact (Finset.mem_erase.mp hv).1 (Subtype.ext hv0)
  · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hw0
    exact (Finset.mem_erase.mp w.2).1 (congrArg Subtype.val hw0)

/-- Choosing `v₀ ∈ S` identifies `sBrauerZeroSumPi S A` with unconstrained functions on
`S.erase v₀`, setting the value at `v₀` to minus the sum over `S.erase v₀`. -/
@[expose]
def sBrauerZeroSumPiEquivErase {ι : Type*} [DecidableEq ι] {S : Finset ι} {v₀ : ι}
    (hv₀ : v₀ ∈ S) (A : Type*) [AddCommGroup A] :
    sBrauerZeroSumPi S A ≃+ (S.erase v₀ → A) where
  toFun f := fun w ↦ f.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩
  invFun g := ⟨fun v ↦ if hv : v.1 = v₀ then -∑ w : S.erase v₀, g w
    else g ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, by
    rw [mem_sBrauerZeroSumPi_iff]
    let u₀ : S := ⟨v₀, hv₀⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
    have head_eq : (if hv : u₀.1 = v₀ then -∑ w : S.erase v₀, g w
        else g ⟨u₀.1, Finset.mem_erase.mpr ⟨hv, u₀.2⟩⟩) = -∑ w : S.erase v₀, g w := by
      simp [u₀]
    rw [head_eq, sBrauer_sum_erase_coe hv₀]
    have tail_eq : (∑ w : S.erase v₀,
        if hv : w.1 = v₀ then -∑ u : S.erase v₀, g u
        else g ⟨w.1, Finset.mem_erase.mpr ⟨hv, Finset.mem_of_mem_erase w.2⟩⟩) =
        ∑ w : S.erase v₀, g w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hne : w.1 ≠ v₀ := (Finset.mem_erase.mp w.2).1
      simp [hne]
    rw [tail_eq, neg_add_cancel]⟩
  left_inv f := by
    ext v
    dsimp only
    by_cases hv : v.1 = v₀
    · simp only [hv, ↓reduceDIte]
      let u₀ : S := ⟨v₀, hv₀⟩
      have hvu : v = u₀ := Subtype.ext hv
      rw [hvu]
      have hsum : ∑ u : S, f.1 u = 0 := f.2
      rw [← Finset.add_sum_erase Finset.univ f.1 (Finset.mem_univ u₀),
        sBrauer_sum_erase_coe hv₀] at hsum
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    · simp [hv]
  right_inv g := by
    ext w
    have hne : w.1 ≠ v₀ := (Finset.mem_erase.mp w.2).1
    simp [hne]
  map_add' _ _ := rfl

/-- Packages a bijective additive homomorphism `f : A →+ B` as an `AddEquiv` whose forward
coercion is definitionally `f`. -/
@[expose]
def sBrauerAddEquivOfBijective {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (hf : Function.Bijective f) : A ≃+ B where
  toFun := f
  invFun := (Equiv.ofBijective f hf).symm
  left_inv := (Equiv.ofBijective f hf).left_inv
  right_inv := (Equiv.ofBijective f hf).right_inv
  map_add' := f.map_add'

/-- The hyperplane subgroup of `m`-torsion elements in `(ℚ/ℤ)^S` summing to zero in `ℚ/ℤ`. -/
abbrev sBrauerZeroSumTuple {ι : Type*} (S : Finset ι) (m : ℕ) :
    AddSubgroup (S → AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) :=
  sBrauerZeroSumPi S (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ))

/-- Membership in `sBrauerZeroSumTuple S m`, expressed in `AddCircle (1 : ℚ)`. -/
theorem mem_sBrauerZeroSumTuple_iff {ι : Type*} {S : Finset ι} {m : ℕ}
    {f : S → AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)} :
    f ∈ sBrauerZeroSumTuple S m ↔ ∑ v : S, (f v : AddCircle (1 : ℚ)) = 0 := by
  rw [mem_sBrauerZeroSumPi_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
  change (AddSubgroup.subtype _ (∑ v : S, f v) = 0) ↔ _
  rw [map_sum]
  rfl

/-- Canonical additive equivalence `ZMod m ≃+ (AddCircle (1 : ℚ))[m]` via `ZMod.toRatAddCircle m`
for `m ≠ 0`. -/
@[expose]
def sBrauerZModEquivTorsion (m : ℕ) (hm : m ≠ 0) :
    ZMod m ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ) :=
  let _ : NeZero m := ⟨hm⟩
  sBrauerAddEquivOfBijective
    { toFun := fun z ↦ ⟨ZMod.toRatAddCircle m z, by
        rw [← ZMod.toRatAddCircle_range m]
        exact ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
    ⟨fun x y h ↦ ZMod.toRatAddCircle_injective m (congrArg Subtype.val h),
      fun u ↦ by
        have hu : u.1 ∈ (ZMod.toRatAddCircle m).range := by
          rw [ZMod.toRatAddCircle_range m]
          exact u.2
        obtain ⟨z, hz⟩ := hu
        exact ⟨z, Subtype.ext hz⟩⟩

@[simp]
theorem coe_sBrauerZModEquivTorsion_apply (m : ℕ) (hm : m ≠ 0) (z : ZMod m) :
    (sBrauerZModEquivTorsion m hm z : AddCircle (1 : ℚ)) = ZMod.toRatAddCircle m z :=
  rfl

theorem finite_torsionBy_ratAddCircle {m : ℕ} (hm : m ≠ 0) :
    Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) := by
  let _ : NeZero m := ⟨hm⟩
  exact Finite.of_equiv (ZMod m) (sBrauerZModEquivTorsion m hm).toEquiv

theorem natCard_torsionBy_ratAddCircle {m : ℕ} (hm : m ≠ 0) :
    Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) = m :=
  (Nat.card_congr (sBrauerZModEquivTorsion m hm).symm.toEquiv).trans (Nat.card_zmod m)

/-- Reindexing the domain of a function group `(α → A) ≃+ (β → A)` along `e : α ≃ β`. -/
@[expose]
def sBrauerPiCongrDom {α β A : Type*} [AddCommGroup A] (e : α ≃ β) :
    (α → A) ≃+ (β → A) where
  toFun f b := f (e.symm b)
  invFun g a := g (e a)
  left_inv f := funext fun a ↦ congrArg f (e.symm_apply_apply a)
  right_inv g := funext fun b ↦ congrArg g (e.apply_symm_apply b)
  map_add' _ _ := rfl

/-- For nonempty `S` and `m ≠ 0`, `sBrauerZeroSumTuple S m ≃+ (Fin (S.card - 1) → ZMod m)`. -/
@[expose]
def sBrauerZeroSumTupleEquivFinZMod {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {m : ℕ} (hm : m ≠ 0) :
    sBrauerZeroSumTuple S m ≃+ (Fin (S.card - 1) → ZMod m) := by
  classical
  let v₀ := hS.choose
  have hv₀ : v₀ ∈ S := hS.choose_spec
  have hcard : Fintype.card (S.erase v₀) = S.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv₀]
  exact ((sBrauerZeroSumPiCongr S (sBrauerZModEquivTorsion m hm).symm).trans
    (sBrauerZeroSumPiEquivErase hv₀ (ZMod m))).trans
    (sBrauerPiCongrDom (Fintype.equivFinOfCardEq hcard))

theorem natCard_sBrauerZeroSumTuple_of_nonempty {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {m : ℕ} (hm : m ≠ 0) :
    Nat.card (sBrauerZeroSumTuple S m) = m ^ (S.card - 1) := by
  let _ : NeZero m := ⟨hm⟩
  rw [Nat.card_congr (sBrauerZeroSumTupleEquivFinZMod hS hm).toEquiv, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin]

private lemma sBrauer_coe_intCast_ratAddCircle (z : ℤ) :
    (((z : ℤ) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
  have hz : ((z : ℤ) : ℚ) = z • (1 : ℚ) := by simp [zsmul_eq_mul]
  rw [hz, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

private lemma sBrauer_torsion_nsmul_surjective {d m : ℕ} (hm : m ≠ 0) (hdm : d ∣ m) :
    Function.Surjective (fun x : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ) ↦
      (⟨(m / d) • x.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← mul_nsmul, Nat.div_mul_cancel hdm]
        exact AddSubgroup.torsionBy.nsmul_iff.mp x.2⟩ :
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (d : ℤ))) := by
  intro y
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdm
  let _ : NeZero d := ⟨hd⟩
  obtain ⟨a, ha⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (n := d)
    (AddSubgroup.torsionBy.nsmul_iff.mp y.2)
  let x₀ : AddCircle (1 : ℚ) := ((a.val / m : ℚ) : AddCircle (1 : ℚ))
  have hx₀ : x₀ ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    have hmul : (m : ℚ) * ((a.val : ℚ) / m) = ((a.val : ℤ) : ℚ) := by
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      field_simp [hmQ]
      norm_cast
    change m • ((a.val / m : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hmul]
    exact sBrauer_coe_intCast_ratAddCircle (a.val : ℤ)
  refine ⟨⟨x₀, hx₀⟩, Subtype.ext ?_⟩
  change (m / d) • ((a.val / m : ℚ) : AddCircle (1 : ℚ)) = y.1
  rw [← ha, ZMod.toRatAddCircle_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  obtain ⟨k, rfl⟩ := hdm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hk : k ≠ 0 := right_ne_zero_of_mul hm
  rw [Nat.mul_div_cancel_left k hd_pos]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast
  field_simp [hdQ, hkQ]

/-- Multiplication by `m / d` maps `sBrauerZeroSumTuple S m` surjectively onto
`sBrauerZeroSumTuple S d` for every `d ∣ m` (`m ≠ 0`). -/
theorem sBrauerZeroSumTuple_nsmul_surjective {ι : Type*} (S : Finset ι) {d m : ℕ}
    (hm : m ≠ 0) (hdm : d ∣ m) :
    Function.Surjective (fun f : sBrauerZeroSumTuple S m ↦
      (⟨fun v ↦ ⟨(m / d) • (f.1 v).1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← mul_nsmul, Nat.div_mul_cancel hdm]
        exact AddSubgroup.torsionBy.nsmul_iff.mp (f.1 v).2⟩, by
        rw [mem_sBrauerZeroSumTuple_iff]
        change ∑ v : S, (m / d) • ((f.1 v).1 : AddCircle (1 : ℚ)) = 0
        rw [← Finset.smul_sum, mem_sBrauerZeroSumTuple_iff.mp f.2, smul_zero]⟩ :
        sBrauerZeroSumTuple S d)) := by
  classical
  by_cases hS : S.Nonempty
  · intro g
    let v₀ := hS.choose
    have hv₀ : v₀ ∈ S := hS.choose_spec
    let g_er := sBrauerZeroSumPiEquivErase hv₀ _ g
    have hsurj := sBrauer_torsion_nsmul_surjective hm hdm
    choose lift_fn hlift_fn using fun w : S.erase v₀ ↦ hsurj (g_er w)
    let f : sBrauerZeroSumTuple S m := (sBrauerZeroSumPiEquivErase hv₀ _).symm lift_fn
    refine ⟨f, ?_⟩
    apply (sBrauerZeroSumPiEquivErase hv₀ _).injective
    funext w
    apply Subtype.ext
    have hfw : f.1 ⟨w.1, Finset.mem_of_mem_erase w.2⟩ = lift_fn w :=
      congrFun ((sBrauerZeroSumPiEquivErase hv₀ _).apply_symm_apply lift_fn) w
    dsimp only [sBrauerZeroSumPiEquivErase, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hfw]
    exact congrArg Subtype.val (hlift_fn w)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hsub : Subsingleton (sBrauerZeroSumTuple (∅ : Finset ι) d) :=
      subsingleton_sBrauerZeroSumPi_of_card_le_one (by simp) _
    intro g
    exact ⟨0, hsub.elim _ g⟩

end ZeroSumHyperplane

/-! ### The $S$-unramified Brauer subgroup and $m$-torsion étale $H^2_S(K, \mu_m)$ -/

section SubgroupsAndKummer

variable (K : Type) [Field K] [NumberField K]

/-- The subgroup $\mathrm{Br}_S(K) \subseteq \mathrm{Br}(K)$ of global Brauer classes whose finite
local invariants vanish at every finite place outside `S`. -/
@[expose]
def unramifiedOutsideBrauer (S : Finset (HeightOneSpectrum (𝓞 K))) : AddSubgroup (Br K) where
  carrier := {x : Br K | ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → finiteInvAt K v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy v hv := by rw [map_add, hx v hv, hy v hv, add_zero]
  neg_mem' {x} hf v hv := by rw [map_neg, hf v hv, neg_zero]

theorem mem_unramifiedOutsideBrauer_iff {S : Finset (HeightOneSpectrum (𝓞 K))} {x : Br K} :
    x ∈ unramifiedOutsideBrauer K S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → finiteInvAt K v x = 0 :=
  Iff.rfl

/-- A global Brauer class lies in `unramifiedOutsideBrauer K S` iff `brauerSupport K x ⊆ S`. -/
theorem mem_unramifiedOutsideBrauer_iff_brauerSupport_subset
    {S : Finset (HeightOneSpectrum (𝓞 K))} {x : Br K} :
    x ∈ unramifiedOutsideBrauer K S ↔ brauerSupport K x ⊆ S := by
  rw [mem_unramifiedOutsideBrauer_iff, Finset.subset_iff]
  constructor
  · intro hx v hv
    by_contra hvS
    exact (mem_brauerSupport K).mp hv (hx v hvS)
  · intro hsub v hvS
    exact finiteInvAt_eq_zero_of_notMem_brauerSupport K fun hv ↦ hvS (hsub hv)

/-- Characterization of `unramifiedOutsideBrauer K S` via local `K_v`-base-change vanishing. -/
theorem mem_unramifiedOutsideBrauer_iff_brBaseChange_eq_zero
    {S : Finset (HeightOneSpectrum (𝓞 K))} {x : Br K} :
    x ∈ unramifiedOutsideBrauer K S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → brBaseChange K (v.adicCompletion K) x = 0 := by
  simp_rw [mem_unramifiedOutsideBrauer_iff, finiteInvAt_eq_zero_iff]

/-- Monotonicity of `unramifiedOutsideBrauer K S` in `S`. -/
theorem unramifiedOutsideBrauer_mono {S T : Finset (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T) :
    unramifiedOutsideBrauer K S ≤ unramifiedOutsideBrauer K T :=
  fun _ hx v hvT ↦ hx v fun hvS ↦ hvT (hST hvS)

/-- Reciprocity law restricted to `S` and infinite places for `x ∈ unramifiedOutsideBrauer K S`. -/
theorem sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero {S : Finset (HeightOneSpectrum (𝓞 K))}
    {x : Br K} (hx : x ∈ unramifiedOutsideBrauer K S) :
    ∑ v ∈ S, finiteInvAt K v x + ∑ w : InfinitePlace K, infiniteInvAt K w x = 0 := by
  have hsub : brauerSupport K x ⊆ S :=
    (mem_unramifiedOutsideBrauer_iff_brauerSupport_subset K).mp hx
  rw [← sumLocalInv_brLocalization K x hsub, sumLocalInv_brLocalization_eq_zero]

/-- The $m$-torsion $S$-unramified Brauer subgroup
$\mathrm{Br}_S(K)[m] = \mathrm{Br}_S(K) \cap \mathrm{Br}(K)[m]$. -/
@[expose]
def sBrauerTorsion (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) : AddSubgroup (Br K) :=
  unramifiedOutsideBrauer K S ⊓ AddSubgroup.torsionBy (Br K) (m : ℤ)

@[simp]
theorem mem_sBrauerTorsion_iff {S : Finset (HeightOneSpectrum (𝓞 K))} {m : ℕ} {x : Br K} :
    x ∈ sBrauerTorsion K S m ↔ x ∈ unramifiedOutsideBrauer K S ∧ m • x = 0 := by
  rw [sBrauerTorsion, AddSubgroup.mem_inf, AddSubgroup.torsionBy.nsmul_iff]

theorem sBrauerTorsion_mono_places {S T : Finset (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T)
    (m : ℕ) :
    sBrauerTorsion K S m ≤ sBrauerTorsion K T m :=
  inf_le_inf_right _ (unramifiedOutsideBrauer_mono K hST)

theorem sBrauerTorsion_mono_dvd (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ}
    (hdm : d ∣ m) :
    sBrauerTorsion K S d ≤ sBrauerTorsion K S m := by
  intro x hx
  rw [mem_sBrauerTorsion_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  obtain ⟨k, rfl⟩ := hdm
  rw [mul_nsmul, hx.2, smul_zero]

theorem finiteInvAt_mem_torsionBy_of_mem_sBrauerTorsion
    {S : Finset (HeightOneSpectrum (𝓞 K))} {m : ℕ} {x : Br K}
    (hx : x ∈ sBrauerTorsion K S m) (v : HeightOneSpectrum (𝓞 K)) :
    finiteInvAt K v x ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ((mem_sBrauerTorsion_iff K).mp hx).2, map_zero]

/-- The Kummer-to-Brauer homomorphism $H^2(G_F, \mu_m) \to \mathrm{Br}(F)$ induced by
`TauCeti.h2KummerToUnits F m`. -/
@[expose]
def sBrauerKummerToBr (F : Type) [Field F] (m : ℕ) :
    H2 (AbsoluteGaloisGroup F) (KummerCoeff F m) →+ Br F :=
  (((explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm.trans
    (unitsRepH2Equiv F)).toAddMonoidHom.comp
      (TauCeti.h2KummerToUnits F m).hom.toAddMonoidHom).comp
    (explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (KummerCoeff F m)).toAddMonoidHom

/-- Compatibility of `sBrauerKummerToBr` with `TauCeti.ClassFieldTheory.h2MuToBr`. -/
theorem sBrauerKummerToBr_eq_h2MuToBr (F : Type) [Field F] (m : ℕ)
    (y : H2 (AbsoluteGaloisGroup F) (KummerCoeff F m)) :
    sBrauerKummerToBr F m y = h2MuToBr m F (muNRepH2Equiv m F y) :=
  (h2MuToBr_muNRepH2Equiv m F y).symm

/-- Injectivity of `sBrauerKummerToBr F m` when `(m : F)` is a unit. -/
theorem sBrauerKummerToBr_injective {F : Type} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    Function.Injective (sBrauerKummerToBr F m) := by
  intro y₁ y₂ hy
  rw [sBrauerKummerToBr_eq_h2MuToBr, sBrauerKummerToBr_eq_h2MuToBr] at hy
  exact (muNRepH2Equiv m F).injective (h2MuToBr_injective m F hm hy)

/-- Explicit existential form of the `sBrauerKummerToBr F m` image characterization, avoiding
`whnf` unfolding of `AddMonoidHom.range` on explicit degree-two cohomology. -/
theorem exists_sBrauerKummerToBr_eq_iff {F : Type} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (x : Br F) :
    (∃ y, sBrauerKummerToBr F m y = x) ↔ m • x = 0 := by
  rw [← h2MuToBr_range m F hm x]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨muNRepH2Equiv m F y, (sBrauerKummerToBr_eq_h2MuToBr F m y).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(muNRepH2Equiv m F).symm z, by
      rw [sBrauerKummerToBr_eq_h2MuToBr, AddEquiv.apply_symm_apply]⟩

/-- The image of `sBrauerKummerToBr F m` is the `m`-torsion of `Br F` when `(m : F)` is a unit. -/
theorem mem_range_sBrauerKummerToBr_iff {F : Type} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (x : Br F) :
    x ∈ (sBrauerKummerToBr F m).range ↔ m • x = 0 :=
  exists_sBrauerKummerToBr_eq_iff hm x

/-- The unramified-outside-`S` degree-two Kummer Galois cohomology subgroup
$H^2_S(K, \mu_m) \subseteq H^2(G_K, \mu_m)$, pulled back along `sBrauerKummerToBr K m`. -/
@[expose]
def unramifiedOutsideH2Kummer (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    AddSubgroup (H2 (AbsoluteGaloisGroup K) (KummerCoeff K m)) :=
  (unramifiedOutsideBrauer K S).comap (sBrauerKummerToBr K m)

@[simp]
theorem mem_unramifiedOutsideH2Kummer_iff {S : Finset (HeightOneSpectrum (𝓞 K))} {m : ℕ}
    {y : H2 (AbsoluteGaloisGroup K) (KummerCoeff K m)} :
    y ∈ unramifiedOutsideH2Kummer K S m ↔
      sBrauerKummerToBr K m y ∈ unramifiedOutsideBrauer K S :=
  Iff.rfl

theorem sBrauerKummerToBr_mem_sBrauerTorsion {S : Finset (HeightOneSpectrum (𝓞 K))} {m : ℕ}
    (hm : m ≠ 0) {y : H2 (AbsoluteGaloisGroup K) (KummerCoeff K m)}
    (hy : y ∈ unramifiedOutsideH2Kummer K S m) :
    sBrauerKummerToBr K m y ∈ sBrauerTorsion K S m := by
  have hmU : IsUnit (m : K) := (Nat.cast_ne_zero.mpr hm).isUnit
  rw [mem_sBrauerTorsion_iff]
  exact ⟨hy, (exists_sBrauerKummerToBr_eq_iff hmU _).mp ⟨y, rfl⟩⟩

/-- Restricted Kummer homomorphism $H^2_S(K, \mu_m) \to+ \mathrm{Br}_S(K)[m]$ for `m ≠ 0`. -/
@[expose]
def sBrauerKummerToTorsionHom (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) (hm : m ≠ 0) :
    unramifiedOutsideH2Kummer K S m →+ sBrauerTorsion K S m where
  toFun y := ⟨sBrauerKummerToBr K m y.1, sBrauerKummerToBr_mem_sBrauerTorsion K hm y.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' y₁ y₂ := Subtype.ext (map_add _ y₁.1 y₂.1)

theorem bijective_sBrauerKummerToTorsionHom (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (hm : m ≠ 0) :
    Function.Bijective (sBrauerKummerToTorsionHom K S m hm) := by
  have hmU : IsUnit (m : K) := (Nat.cast_ne_zero.mpr hm).isUnit
  refine ⟨fun y₁ y₂ h ↦ Subtype.ext (sBrauerKummerToBr_injective hmU (congrArg Subtype.val h)),
    fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := (exists_sBrauerKummerToBr_eq_iff hmU x.1).mpr
    ((mem_sBrauerTorsion_iff K).mp x.2).2
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  rw [mem_unramifiedOutsideH2Kummer_iff, hy]
  exact ((mem_sBrauerTorsion_iff K).mp x.2).1

/-- **Kummer–Brauer $S$-Unramified Isomorphism**: for every number field `K`, finite set of finite
places `S`, and `m ≠ 0`, `TauCeti.h2KummerToUnits K m` induces $H^2_S(K, \mu_m) \simeq_+
\mathrm{Br}_S(K)[m]$. -/
@[expose]
def unramifiedOutsideH2KummerEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) (hm : m ≠ 0) :
    unramifiedOutsideH2Kummer K S m ≃+ sBrauerTorsion K S m :=
  sBrauerAddEquivOfBijective (sBrauerKummerToTorsionHom K S m hm)
    (bijective_sBrauerKummerToTorsionHom K S m hm)

theorem coe_unramifiedOutsideH2KummerEquiv_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : ℕ) (hm : m ≠ 0) (y : unramifiedOutsideH2Kummer K S m) :
    (unramifiedOutsideH2KummerEquiv K S m hm y : Br K) = sBrauerKummerToBr K m y.1 :=
  rfl

end SubgroupsAndKummer

/-! ### Archimedean vanishing at odd $m$ and exact hyperplane isomorphisms -/

section ArchimedeanAndHyperplane

private lemma sBrauer_eq_zero_of_two_nsmul_of_odd_nsmul {A : Type*} [AddMonoid A] {a : A}
    (h2 : 2 • a = 0) {m : ℕ} (hm : Odd m) (hma : m • a = 0) :
    a = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have hexp : (2 * k + 1) • a = a := by
    rw [add_nsmul, one_nsmul, mul_nsmul, h2, smul_zero, zero_add]
  rw [← hexp, hma]

/-- **Archimedean Odd-Torsion Vanishing**: for every field `F`, infinite place `w`, and Brauer
class `x : Br F` killed by an odd integer `m`, `infiniteInvAt F w x = 0`. -/
theorem infiniteInvAt_eq_zero_of_odd_torsion (F : Type) [Field F] (w : InfinitePlace F)
    {m : ℕ} (hm : Odd m) {x : Br F} (hx : m • x = 0) :
    infiniteInvAt F w x = 0 := by
  have h2 : 2 • infiniteInvAt F w x = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp (infiniteInvAt_mem_torsionBy_two F w x)
  have hmx : m • infiniteInvAt F w x = 0 := by
    rw [← map_nsmul, hx, map_zero]
  exact sBrauer_eq_zero_of_two_nsmul_of_odd_nsmul h2 hm hmx

/-- Localization of an odd-torsion Brauer class at any infinite place vanishes. -/
theorem brBaseChange_infinitePlace_eq_zero_of_odd_torsion (F : Type) [Field F]
    (w : InfinitePlace F) {m : ℕ} (hm : Odd m) {x : Br F} (hx : m • x = 0) :
    brBaseChange F w.Completion x = 0 :=
  (infiniteInvAt_eq_zero_iff F w x).mp (infiniteInvAt_eq_zero_of_odd_torsion F w hm hx)

variable (K : Type) [Field K] [NumberField K]

/-- For odd `m` and `x ∈ sBrauerTorsion K S m`, the finite local invariants over `S` sum to zero. -/
theorem sum_finiteInvAt_eq_zero_of_mem_sBrauerTorsion_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} {m : ℕ} (hm : Odd m) {x : Br K}
    (hx : x ∈ sBrauerTorsion K S m) :
    ∑ v ∈ S, finiteInvAt K v x = 0 := by
  obtain ⟨hxS, hxm⟩ := (mem_sBrauerTorsion_iff K).mp hx
  have hsum := sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K hxS
  have harch : ∑ w : InfinitePlace K, infiniteInvAt K w x = 0 :=
    Finset.sum_eq_zero fun w _ ↦ infiniteInvAt_eq_zero_of_odd_torsion K w hm hxm
  rwa [harch, add_zero] at hsum

private lemma sBrauer_eq_zero_of_local_inv_eq_zero {x : Br K}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), finiteInvAt K v x = 0)
    (hinf : ∀ w : InfinitePlace K, infiniteInvAt K w x = 0) :
    x = 0 := by
  apply brLocalization_injective K
  rw [map_zero]
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · change (brLocalization K x).1 v = 0
    rw [brLocalization_fst_apply, ← finiteInvAt_eq_zero_iff]
    exact hfin v
  · change (brLocalization K x).2 w = 0
    rw [brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff]
    exact hinf w

/-- Local-invariant restriction homomorphism from `sBrauerTorsion K S m` to
`sBrauerZeroSumTuple S m` when archimedean invariants vanish on `sBrauerTorsion K S m`. -/
@[expose]
def sBrauerLocalInvToZeroSumHom (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (harch : ∀ (x : sBrauerTorsion K S m) (w : InfinitePlace K), infiniteInvAt K w x.1 = 0) :
    sBrauerTorsion K S m →+ sBrauerZeroSumTuple S m where
  toFun x :=
    ⟨fun v ↦ ⟨finiteInvAt K v.1 x.1,
      finiteInvAt_mem_torsionBy_of_mem_sBrauerTorsion K x.2 v.1⟩,
      by
        rw [mem_sBrauerZeroSumTuple_iff, Finset.univ_eq_attach,
          Finset.sum_attach S (fun v ↦ finiteInvAt K v x.1)]
        have hsum := sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K
          ((mem_sBrauerTorsion_iff K).mp x.2).1
        have hinf : ∑ w : InfinitePlace K, infiniteInvAt K w x.1 = 0 :=
          Finset.sum_eq_zero fun w _ ↦ harch x w
        rwa [hinf, add_zero] at hsum⟩
  map_zero' := Subtype.ext (funext fun v ↦ Subtype.ext (map_zero (finiteInvAt K v.1)))
  map_add' x y := Subtype.ext (funext fun v ↦
    Subtype.ext (map_add (finiteInvAt K v.1) x.1 y.1))

theorem bijective_sBrauerLocalInvToZeroSumHom (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (harch : ∀ (x : sBrauerTorsion K S m) (w : InfinitePlace K), infiniteInvAt K w x.1 = 0) :
    Function.Bijective (sBrauerLocalInvToZeroSumHom K S m harch) :=
  ⟨fun x y hxy ↦ by
    apply Subtype.ext
    rw [← sub_eq_zero]
    have hsub_mem : x.1 - y.1 ∈ sBrauerTorsion K S m := sub_mem x.2 y.2
    refine sBrauer_eq_zero_of_local_inv_eq_zero K (fun v ↦ ?_) (fun w ↦ harch (x - y) w)
    by_cases hv : v ∈ S
    · have hpt : finiteInvAt K v x.1 = finiteInvAt K v y.1 :=
        congrArg (fun f : sBrauerZeroSumTuple S m ↦ (f.1 ⟨v, hv⟩).1) hxy
      rw [map_sub, hpt, sub_self]
    · exact ((mem_sBrauerTorsion_iff K).mp hsub_mem).1 v hv,
    fun f ↦ by
      classical
      let F : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ) :=
        fun v ↦ if hv : v ∈ S then (f.1 ⟨v, hv⟩).1 else 0
      have hFS : ∀ v ∉ S, F v = 0 := fun v hv ↦ by simp [F, hv]
      have hFsum : ∑ v ∈ S, F v + ∑ _w : InfinitePlace K, (0 : AddCircle (1 : ℚ)) = 0 := by
        rw [Finset.sum_const_zero, add_zero, ← Finset.sum_attach S F]
        have hatt : (∑ v ∈ S.attach, F v.1) = ∑ v : S, (f.1 v).1 := by
          rw [Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun v _ ↦ by simp [F, v.2]
        rw [hatt]
        exact mem_sBrauerZeroSumTuple_iff.mp f.2
      obtain ⟨x, hfin, hinf⟩ := exists_br_of_sum_eq_zero K S F hFS (fun _ ↦ 0)
        (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hFsum
      have hmx : m • x = 0 := by
        refine sBrauer_eq_zero_of_local_inv_eq_zero K (fun v ↦ ?_) (fun w ↦ ?_)
        · rw [map_nsmul, hfin v]
          by_cases hv : v ∈ S
          · simp only [F, hv, ↓reduceDIte]
            exact AddSubgroup.torsionBy.nsmul_iff.mp (f.1 ⟨v, hv⟩).2
          · simp [F, hv]
        · rw [map_nsmul, hinf w, smul_zero]
      have hxS : x ∈ sBrauerTorsion K S m := by
        rw [mem_sBrauerTorsion_iff]
        refine ⟨fun v hv ↦ ?_, hmx⟩
        rw [hfin v]
        simp [F, hv]
      refine ⟨⟨x, hxS⟩, Subtype.ext (funext fun v ↦ Subtype.ext ?_)⟩
      change finiteInvAt K v.1 x = (f.1 v).1
      rw [hfin v.1]
      simp [F, v.2]⟩

/-- Master hyperplane equivalence: whenever every class in `sBrauerTorsion K S m` has vanishing
archimedean invariants, restricting `finiteInvAt` to `S` gives an additive isomorphism onto
`sBrauerZeroSumTuple S m`. -/
@[expose]
def sBrauerTorsionEquivZeroSumOfArchimedeanZero (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (harch : ∀ (x : sBrauerTorsion K S m) (w : InfinitePlace K), infiniteInvAt K w x.1 = 0) :
    sBrauerTorsion K S m ≃+ sBrauerZeroSumTuple S m :=
  sBrauerAddEquivOfBijective (sBrauerLocalInvToZeroSumHom K S m harch)
    (bijective_sBrauerLocalInvToZeroSumHom K S m harch)

/-- **Exact Hasse–Brauer–Noether Hyperplane Isomorphism (Odd Exponent)**: for odd `m : ℕ`,
`sBrauerTorsion K S m` is canonically isomorphic via finite local invariants to
`sBrauerZeroSumTuple S m`. -/
@[expose]
def sBrauerTorsionEquivZeroSumOfOdd (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (hm : Odd m) :
    sBrauerTorsion K S m ≃+ sBrauerZeroSumTuple S m :=
  sBrauerTorsionEquivZeroSumOfArchimedeanZero K S m fun x w ↦
    infiniteInvAt_eq_zero_of_odd_torsion K w hm ((mem_sBrauerTorsion_iff K).mp x.2).2

@[simp]
theorem coe_sBrauerTorsionEquivZeroSumOfOdd_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (hm : Odd m) (x : sBrauerTorsion K S m) (v : S) :
    ((sBrauerTorsionEquivZeroSumOfOdd K S m hm x).1 v : AddCircle (1 : ℚ)) =
      finiteInvAt K v.1 x.1 :=
  rfl

/-- **Exact Étale/Kummer $H^2_S(K, \mu_m)$ Hyperplane Isomorphism (Odd Exponent)**. -/
@[expose]
def unramifiedOutsideH2KummerEquivZeroSumOfOdd (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (hm : Odd m) :
    unramifiedOutsideH2Kummer K S m ≃+ sBrauerZeroSumTuple S m :=
  (unramifiedOutsideH2KummerEquiv K S m hm.pos.ne').trans
    (sBrauerTorsionEquivZeroSumOfOdd K S m hm)

theorem coe_unramifiedOutsideH2KummerEquivZeroSumOfOdd_apply
    (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) (hm : Odd m)
    (y : unramifiedOutsideH2Kummer K S m) (v : S) :
    ((unramifiedOutsideH2KummerEquivZeroSumOfOdd K S m hm y).1 v : AddCircle (1 : ℚ)) =
      finiteInvAt K v.1 (sBrauerKummerToBr K m y.1) := by
  rw [unramifiedOutsideH2KummerEquivZeroSumOfOdd, AddEquiv.trans_apply,
    coe_sBrauerTorsionEquivZeroSumOfOdd_apply, coe_unramifiedOutsideH2KummerEquiv_apply]

/-- For nonempty `S` and odd `m`, `sBrauerTorsion K S m ≃+ (Fin (S.card - 1) → ZMod m)`. -/
@[expose]
def sBrauerTorsionEquivFinZModOfOdd {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty)
    (m : ℕ) (hm : Odd m) :
    sBrauerTorsion K S m ≃+ (Fin (S.card - 1) → ZMod m) :=
  (sBrauerTorsionEquivZeroSumOfOdd K S m hm).trans
    (sBrauerZeroSumTupleEquivFinZMod hS hm.pos.ne')

/-- For nonempty `S` and odd `m`, `unramifiedOutsideH2Kummer K S m` is isomorphic to
`(Fin (S.card - 1) → ZMod m)`. -/
@[expose]
def unramifiedOutsideH2KummerEquivFinZModOfOdd {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) (m : ℕ) (hm : Odd m) :
    unramifiedOutsideH2Kummer K S m ≃+ (Fin (S.card - 1) → ZMod m) :=
  (unramifiedOutsideH2KummerEquivZeroSumOfOdd K S m hm).trans
    (sBrauerZeroSumTupleEquivFinZMod hS hm.pos.ne')

/-- **Totally Complex Hyperplane Isomorphism (Arbitrary Exponent)**: when every infinite place of
`K` is complex, `sBrauerTorsion K S m ≃+ sBrauerZeroSumTuple S m` for all `m : ℕ`. -/
@[expose]
def sBrauerTorsionEquivZeroSumOfTotallyComplex (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    (hc : ∀ w : InfinitePlace K, w.IsComplex) :
    sBrauerTorsion K S m ≃+ sBrauerZeroSumTuple S m :=
  sBrauerTorsionEquivZeroSumOfArchimedeanZero K S m fun x w ↦
    infiniteInvAt_eq_zero_of_isComplex K w (hc w) x.1

/-- Exact cardinality for totally complex `K`, nonempty `S`, and any `m ≠ 0`. -/
theorem natCard_sBrauerTorsion_of_totallyComplex {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) {m : ℕ} (hm : m ≠ 0) (hc : ∀ w : InfinitePlace K, w.IsComplex) :
    Nat.card (sBrauerTorsion K S m) = m ^ (S.card - 1) :=
  (Nat.card_congr (sBrauerTorsionEquivZeroSumOfTotallyComplex K S m hc).toEquiv).trans
    (natCard_sBrauerZeroSumTuple_of_nonempty hS hm)

end ArchimedeanAndHyperplane

/-! ### Unconditional finiteness for all nonzero exponents -/

section UnconditionalFiniteness

variable (K : Type) [Field K] [NumberField K]

/-- Combined finite-and-archimedean local-invariant embedding of `sBrauerTorsion K S m` into
`(S → (ℚ/ℤ)[m]) × (InfinitePlace K → (ℚ/ℤ)[2])`. -/
@[expose]
def sBrauerFullLocalInvHom (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    sBrauerTorsion K S m →+
      (S → AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) ×
        (InfinitePlace K → AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((2 : ℕ) : ℤ)) where
  toFun x :=
    (fun v ↦ ⟨finiteInvAt K v.1 x.1, finiteInvAt_mem_torsionBy_of_mem_sBrauerTorsion K x.2 v.1⟩,
      fun w ↦ ⟨infiniteInvAt K w x.1, infiniteInvAt_mem_torsionBy_two K w x.1⟩)
  map_zero' := Prod.ext (funext fun v ↦ Subtype.ext (map_zero (finiteInvAt K v.1)))
    (funext fun w ↦ Subtype.ext (map_zero (infiniteInvAt K w)))
  map_add' x y := Prod.ext (funext fun v ↦ Subtype.ext (map_add (finiteInvAt K v.1) x.1 y.1))
    (funext fun w ↦ Subtype.ext (map_add (infiniteInvAt K w) x.1 y.1))

/-- Injectivity of `sBrauerFullLocalInvHom K S m` for every `m : ℕ`. -/
theorem sBrauerFullLocalInvHom_injective (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    Function.Injective (sBrauerFullLocalInvHom K S m) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_
  refine sBrauer_eq_zero_of_local_inv_eq_zero K (fun v ↦ ?_) (fun w ↦ ?_)
  · by_cases hv : v ∈ S
    · exact congrArg (fun p ↦ (p.1 ⟨v, hv⟩).1) hx
    · exact ((mem_sBrauerTorsion_iff K).mp x.2).1 v hv
  · exact congrArg (fun p ↦ (p.2 w).1) hx

/-- **Unconditional Finiteness of $\mathrm{Br}_S(K)[m]$** for all `m ≠ 0` (odd or even). -/
theorem finite_sBrauerTorsion (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ} (hm : m ≠ 0) :
    Finite (sBrauerTorsion K S m) := by
  have hTm : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) :=
    finite_torsionBy_ratAddCircle hm
  have hT2 : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ)) :=
    finite_torsionBy_ratAddCircle (by decide)
  exact Finite.of_injective (sBrauerFullLocalInvHom K S m)
    (sBrauerFullLocalInvHom_injective K S m)

/-- **Unconditional Finiteness of $H^2_S(K, \mu_m)$** for all `m ≠ 0` (odd or even). -/
theorem finite_unramifiedOutsideH2Kummer (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ}
    (hm : m ≠ 0) :
    Finite (unramifiedOutsideH2Kummer K S m) := by
  have : Finite (sBrauerTorsion K S m) := finite_sBrauerTorsion K S hm
  exact Finite.of_equiv (sBrauerTorsion K S m)
    (unramifiedOutsideH2KummerEquiv K S m hm).symm.toEquiv

/-- Scoped finiteness instance for `sBrauerTorsion K S m` under `[NeZero m]`. -/
scoped instance instFiniteSBrauerTorsion (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ)
    [NeZero m] : Finite (sBrauerTorsion K S m) :=
  finite_sBrauerTorsion K S (NeZero.ne m)

/-- Scoped finiteness instance for `unramifiedOutsideH2Kummer K S m` under `[NeZero m]`. -/
scoped instance instFiniteUnramifiedOutsideH2Kummer (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : ℕ) [NeZero m] : Finite (unramifiedOutsideH2Kummer K S m) :=
  finite_unramifiedOutsideH2Kummer K S (NeZero.ne m)

/-- Lagrange divisibility bound `Nat.card (sBrauerTorsion K S m) ∣ m ^ S.card * 2 ^ (r₁ + r₂)` for
arbitrary `K` and `m ≠ 0`. -/
theorem natCard_sBrauerTorsion_dvd (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ}
    (hm : m ≠ 0) :
    Nat.card (sBrauerTorsion K S m) ∣ m ^ S.card * 2 ^ Fintype.card (InfinitePlace K) := by
  have hTm : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m : ℤ)) :=
    finite_torsionBy_ratAddCircle hm
  have hT2 : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ)) :=
    finite_torsionBy_ratAddCircle (by decide)
  have hdvd := AddSubgroup.card_dvd_of_injective (sBrauerFullLocalInvHom K S m)
    (sBrauerFullLocalInvHom_injective K S m)
  rwa [Nat.card_prod, Nat.card_fun, Nat.card_fun, natCard_torsionBy_ratAddCircle hm,
    natCard_torsionBy_ratAddCircle (by decide), Nat.card_eq_fintype_card (α := S),
    Fintype.card_coe, Nat.card_eq_fintype_card (α := InfinitePlace K)] at hdvd

end UnconditionalFiniteness

/-! ### Vanishing for $|S| \le 1$, exact odd-exponent cardinality, and transition surjectivity -/

section CardinalityVanishingTransition

variable (K : Type) [Field K] [NumberField K]

/-- **Single-Prime and Empty-Set Vanishing ($\mathrm{Br}_S(K)[m] = 0$)** for `S.card ≤ 1` and odd
`m`. -/
theorem subsingleton_sBrauerTorsion_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m) :
    Subsingleton (sBrauerTorsion K S m) := by
  have : Subsingleton (sBrauerZeroSumTuple S m) :=
    subsingleton_sBrauerZeroSumPi_of_card_le_one hS _
  exact (sBrauerTorsionEquivZeroSumOfOdd K S m hm).injective.subsingleton

/-- **Single-Prime and Empty-Set Vanishing ($H^2_S(K, \mu_m) = 0$)** for `S.card ≤ 1` and odd
`m`. -/
theorem subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m) :
    Subsingleton (unramifiedOutsideH2Kummer K S m) := by
  have : Subsingleton (sBrauerZeroSumTuple S m) :=
    subsingleton_sBrauerZeroSumPi_of_card_le_one hS _
  exact (unramifiedOutsideH2KummerEquivZeroSumOfOdd K S m hm).injective.subsingleton

/-- Elementwise vanishing of `sBrauerTorsion K S m` when `S.card ≤ 1` and `Odd m`. -/
theorem eq_zero_of_mem_sBrauerTorsion_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m) {x : Br K}
    (hx : x ∈ sBrauerTorsion K S m) :
    x = 0 :=
  congrArg Subtype.val
    ((subsingleton_sBrauerTorsion_of_card_le_one_of_odd K hS hm).elim ⟨x, hx⟩ 0)

/-- Elementwise vanishing of `unramifiedOutsideH2Kummer K S m` when `S.card ≤ 1` and `Odd m`. -/
theorem eq_zero_of_mem_unramifiedOutsideH2Kummer_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m)
    {y : H2 (AbsoluteGaloisGroup K) (KummerCoeff K m)}
    (hy : y ∈ unramifiedOutsideH2Kummer K S m) :
    y = 0 :=
  congrArg Subtype.val
    ((subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd K hS hm).elim ⟨y, hy⟩ 0)

/-- Globally finite-unramified odd-torsion Brauer classes vanish (`S = ∅`). -/
theorem subsingleton_sBrauerTorsion_empty_of_odd {m : ℕ} (hm : Odd m) :
    Subsingleton (sBrauerTorsion K ∅ m) :=
  subsingleton_sBrauerTorsion_of_card_le_one_of_odd K (by simp) hm

/-- Globally finite-unramified odd-exponent degree-two Kummer cohomology vanishes (`S = ∅`). -/
theorem subsingleton_unramifiedOutsideH2Kummer_empty_of_odd {m : ℕ} (hm : Odd m) :
    Subsingleton (unramifiedOutsideH2Kummer K ∅ m) :=
  subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd K (by simp) hm

/-- Odd-torsion Brauer classes unramified outside a single finite place `{v₀}` vanish. -/
theorem subsingleton_sBrauerTorsion_singleton_of_odd (v₀ : HeightOneSpectrum (𝓞 K))
    {m : ℕ} (hm : Odd m) :
    Subsingleton (sBrauerTorsion K {v₀} m) :=
  subsingleton_sBrauerTorsion_of_card_le_one_of_odd K (by simp) hm

/-- Odd-exponent Kummer classes in $H^2_{\{v_0\}}(K, \mu_m)$ unramified outside `{v₀}` vanish. -/
theorem subsingleton_unramifiedOutsideH2Kummer_singleton_of_odd (v₀ : HeightOneSpectrum (𝓞 K))
    {m : ℕ} (hm : Odd m) :
    Subsingleton (unramifiedOutsideH2Kummer K {v₀} m) :=
  subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd K (by simp) hm

theorem natCard_sBrauerTorsion_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m) :
    Nat.card (sBrauerTorsion K S m) = 1 := by
  have : Subsingleton (sBrauerTorsion K S m) :=
    subsingleton_sBrauerTorsion_of_card_le_one_of_odd K hS hm
  exact Nat.card_unique

theorem natCard_unramifiedOutsideH2Kummer_of_card_le_one_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.card ≤ 1) {m : ℕ} (hm : Odd m) :
    Nat.card (unramifiedOutsideH2Kummer K S m) = 1 :=
  (Nat.card_congr (unramifiedOutsideH2KummerEquiv K S m hm.pos.ne').toEquiv).trans
    (natCard_sBrauerTorsion_of_card_le_one_of_odd K hS hm)

/-- **Exact Cardinality of $\mathrm{Br}_S(K)[m]$ (Odd Exponent)** for nonempty `S`. -/
theorem natCard_sBrauerTorsion_of_nonempty_of_odd {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) {m : ℕ} (hm : Odd m) :
    Nat.card (sBrauerTorsion K S m) = m ^ (S.card - 1) :=
  (Nat.card_congr (sBrauerTorsionEquivZeroSumOfOdd K S m hm).toEquiv).trans
    (natCard_sBrauerZeroSumTuple_of_nonempty hS hm.pos.ne')

/-- **Exact Cardinality of $H^2_S(K, \mu_m)$ (Odd Exponent)** for nonempty `S`. -/
theorem natCard_unramifiedOutsideH2Kummer_of_nonempty_of_odd
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty) {m : ℕ} (hm : Odd m) :
    Nat.card (unramifiedOutsideH2Kummer K S m) = m ^ (S.card - 1) :=
  (Nat.card_congr (unramifiedOutsideH2KummerEquivZeroSumOfOdd K S m hm).toEquiv).trans
    (natCard_sBrauerZeroSumTuple_of_nonempty hS hm.pos.ne')

/-- Multiplication transition homomorphism `(m / d) • · : Br_S(K)[m] →+ Br_S(K)[d]` for `d ∣ m`. -/
@[expose]
def sBrauerTorsionTransition (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ} (hdm : d ∣ m) :
    sBrauerTorsion K S m →+ sBrauerTorsion K S d where
  toFun x := ⟨(m / d) • x.1, by
    obtain ⟨hxS, hxm⟩ := (mem_sBrauerTorsion_iff K).mp x.2
    rw [mem_sBrauerTorsion_iff]
    refine ⟨nsmul_mem hxS (m / d), ?_⟩
    rw [← mul_nsmul, Nat.div_mul_cancel hdm, hxm]⟩
  map_zero' := Subtype.ext (smul_zero (m / d))
  map_add' x y := Subtype.ext (nsmul_add x.1 y.1 (m / d))

theorem coe_sBrauerTorsionTransition_apply (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ}
    (hdm : d ∣ m) (x : sBrauerTorsion K S m) :
    (sBrauerTorsionTransition K S hdm x : Br K) = (m / d) • x.1 :=
  rfl

/-- Exact kernel of `sBrauerTorsionTransition`. -/
theorem mem_ker_sBrauerTorsionTransition_iff (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ}
    (hdm : d ∣ m) (x : sBrauerTorsion K S m) :
    x ∈ (sBrauerTorsionTransition K S hdm).ker ↔ x.1 ∈ sBrauerTorsion K S (m / d) := by
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, coe_sBrauerTorsionTransition_apply,
    AddSubgroup.coe_zero, mem_sBrauerTorsion_iff]
  exact ⟨fun h ↦ ⟨((mem_sBrauerTorsion_iff K).mp x.2).1, h⟩, fun h ↦ h.2⟩

/-- **Surjectivity of Torsion Transition Maps on $\mathrm{Br}_S(K)[m]$** for odd `m` and `d ∣ m`. -/
theorem sBrauerTorsionTransition_surjective_of_odd (S : Finset (HeightOneSpectrum (𝓞 K)))
    {d m : ℕ} (hm : Odd m) (hdm : d ∣ m) :
    Function.Surjective (sBrauerTorsionTransition K S hdm) := by
  have hd_odd : Odd d := hm.of_dvd_nat hdm
  intro y
  obtain ⟨f, hf⟩ := sBrauerZeroSumTuple_nsmul_surjective S hm.pos.ne' hdm
    (sBrauerTorsionEquivZeroSumOfOdd K S d hd_odd y)
  let x := (sBrauerTorsionEquivZeroSumOfOdd K S m hm).symm f
  refine ⟨x, ?_⟩
  apply (sBrauerTorsionEquivZeroSumOfOdd K S d hd_odd).injective
  rw [← hf]
  ext v
  change ((sBrauerTorsionEquivZeroSumOfOdd K S d hd_odd
    (sBrauerTorsionTransition K S hdm x)).1 v : AddCircle (1 : ℚ)) = (m / d) • (f.1 v).1
  rw [coe_sBrauerTorsionEquivZeroSumOfOdd_apply, coe_sBrauerTorsionTransition_apply, map_nsmul]
  have hfx : finiteInvAt K v.1 x.1 = (f.1 v).1 := by
    rw [← coe_sBrauerTorsionEquivZeroSumOfOdd_apply K S m hm x v, AddEquiv.apply_symm_apply]
  rw [hfx]

/-- Kummer transition homomorphism $H^2_S(K, \mu_m) \to H^2_S(K, \mu_d)$ for `d ∣ m` (`m ≠ 0`). -/
@[expose]
def unramifiedOutsideH2KummerTransition (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ}
    (hm : m ≠ 0) (hdm : d ∣ m) :
    unramifiedOutsideH2Kummer K S m →+ unramifiedOutsideH2Kummer K S d :=
  let hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdm
  (unramifiedOutsideH2KummerEquiv K S d hd).symm.toAddMonoidHom.comp
    ((sBrauerTorsionTransition K S hdm).comp
      (unramifiedOutsideH2KummerEquiv K S m hm).toAddMonoidHom)

/-- **Surjectivity of Kummer Transition Maps on $H^2_S(K, \mu_m)$** for odd `m` and `d ∣ m`. -/
theorem unramifiedOutsideH2KummerTransition_surjective_of_odd
    (S : Finset (HeightOneSpectrum (𝓞 K))) {d m : ℕ} (hm : Odd m) (hdm : d ∣ m) :
    Function.Surjective (unramifiedOutsideH2KummerTransition K S hm.pos.ne' hdm) :=
  (unramifiedOutsideH2KummerEquiv K S d (hm.of_dvd_nat hdm).pos.ne').symm.surjective.comp <|
    (sBrauerTorsionTransition_surjective_of_odd K S hm hdm).comp
      (unramifiedOutsideH2KummerEquiv K S m hm.pos.ne').surjective

end CardinalityVanishingTransition

/-! ### Concrete witnesses over $\mathbb{Q}$ and $\ell = 2$ real-ramified sharpness -/

section ConcreteWitnessesAndSharpness

/-- The finite place (height-one prime of `𝓞 ℚ`) attached to a rational prime `p`. -/
@[expose]
def sBrauerRatPrimePlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

@[simp]
theorem sBrauerRatPrimePlace_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    sBrauerRatPrimePlace p hp = sBrauerRatPrimePlace q hq ↔ p = q :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective.eq_iff.trans Subtype.ext_iff

@[simp]
theorem natGenerator_sBrauerRatPrimePlace (p : ℕ) (hp : p.Prime) :
    Rat.HeightOneSpectrum.natGenerator (sBrauerRatPrimePlace p hp) = p :=
  congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

theorem absNorm_sBrauerRatPrimePlace (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (sBrauerRatPrimePlace p hp).asIdeal = p := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, natGenerator_sBrauerRatPrimePlace]

/-- The `2`-adic finite place $v_2$ of $\mathbb{Q}$. -/
@[expose]
def sBrauerRatPlaceTwo : HeightOneSpectrum (𝓞 ℚ) :=
  sBrauerRatPrimePlace 2 Nat.prime_two

/-- The `3`-adic finite place $v_3$ of $\mathbb{Q}$. -/
@[expose]
def sBrauerRatPlaceThree : HeightOneSpectrum (𝓞 ℚ) :=
  sBrauerRatPrimePlace 3 Nat.prime_three

/-- The `5`-adic finite place $v_5$ of $\mathbb{Q}$. -/
@[expose]
def sBrauerRatPlaceFive : HeightOneSpectrum (𝓞 ℚ) :=
  sBrauerRatPrimePlace 5 Nat.prime_five

theorem sBrauerRatPlaceThree_ne_five : sBrauerRatPlaceThree ≠ sBrauerRatPlaceFive := by
  rw [sBrauerRatPlaceThree, sBrauerRatPlaceFive, ne_eq, sBrauerRatPrimePlace_inj]
  decide

/-- The two-element finite set $\{v_3, v_5\}$ of finite places of $\mathbb{Q}$, constructed via
`Finset.cons` without requiring decidable equality on ideals. -/
@[expose]
def sBrauerRatThreeFiveFinset : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  Finset.cons sBrauerRatPlaceThree {sBrauerRatPlaceFive}
    (fun hm ↦ sBrauerRatPlaceThree_ne_five (Finset.mem_singleton.mp hm))

@[simp]
theorem mem_sBrauerRatThreeFiveFinset_iff {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ sBrauerRatThreeFiveFinset ↔ v = sBrauerRatPlaceThree ∨ v = sBrauerRatPlaceFive := by
  rw [sBrauerRatThreeFiveFinset, Finset.mem_cons, Finset.mem_singleton]

@[simp]
theorem card_sBrauerRatThreeFiveFinset : sBrauerRatThreeFiveFinset.card = 2 :=
  rfl

private lemma sBrauer_one_third_mem_torsion :
    ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∈
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((3 : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← AddCircle.coe_nsmul]
  have hmul : 3 • (1 / 3 : ℚ) = (1 : ℚ) := by norm_num
  rw [hmul, AddCircle.coe_period]

private lemma sBrauer_neg_one_third_mem_torsion :
    ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∈
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((3 : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← AddCircle.coe_nsmul]
  have hmul : 3 • (-1 / 3 : ℚ) = ((-1 : ℤ) : ℚ) := by norm_num
  rw [hmul]
  exact sBrauer_coe_intCast_ratAddCircle (-1)

private lemma sBrauer_one_third_ne_zero :
    ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  have heq : ZMod.toRatAddCircle 3 (1 : ZMod 3) = ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
    simpa using ZMod.toRatAddCircle_natCast 3 1
  rw [← heq, ne_eq, ZMod.toRatAddCircle_eq_zero]
  decide

/-- Existence of the cubic Brauer witness in $\mathrm{Br}_{\{v_3, v_5\}}(\mathbb{Q})[3]$ with
local invariants $+1/3$ at $v_3$ and $-1/3$ at $v_5$. -/
private theorem exists_sBrauerRatCubicWitness :
    ∃ c : sBrauerTorsion ℚ sBrauerRatThreeFiveFinset 3,
      finiteInvAt ℚ sBrauerRatPlaceThree (c : Br ℚ) = ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∧
      finiteInvAt ℚ sBrauerRatPlaceFive (c : Br ℚ) = ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  let f : HeightOneSpectrum (𝓞 ℚ) → AddCircle (1 : ℚ) := fun v ↦
    if v = sBrauerRatPlaceThree then ((1 / 3 : ℚ) : AddCircle (1 : ℚ))
    else if v = sBrauerRatPlaceFive then ((-1 / 3 : ℚ) : AddCircle (1 : ℚ))
    else 0
  have hfS : ∀ v ∉ sBrauerRatThreeFiveFinset, f v = 0 := by
    intro v hv
    rw [mem_sBrauerRatThreeFiveFinset_iff, not_or] at hv
    simp [f, hv.1, hv.2]
  have hsum : ∑ v ∈ sBrauerRatThreeFiveFinset, f v +
      ∑ _w : InfinitePlace ℚ, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_const_zero, add_zero, sBrauerRatThreeFiveFinset, Finset.sum_cons,
      Finset.sum_singleton]
    have hf3 : f sBrauerRatPlaceThree = ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by simp [f]
    have hf5 : f sBrauerRatPlaceFive = ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
      simp [f, sBrauerRatPlaceThree_ne_five.symm]
    rw [hf3, hf5, ← AddCircle.coe_add]
    have hq : (1 / 3 : ℚ) + (-1 / 3 : ℚ) = 0 := by ring
    rw [hq, AddCircle.coe_zero]
  obtain ⟨x, hx_fin, hx_inf⟩ := exists_br_of_sum_eq_zero ℚ sBrauerRatThreeFiveFinset f hfS
    (fun _ ↦ 0) (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum
  have hx3 : 3 • x = 0 := by
    refine sBrauer_eq_zero_of_local_inv_eq_zero ℚ (fun v ↦ ?_) (fun w ↦ ?_)
    · rw [map_nsmul, hx_fin v]
      by_cases hv3 : v = sBrauerRatPlaceThree
      · simp only [f, hv3, ↓reduceIte]
        exact AddSubgroup.torsionBy.nsmul_iff.mp sBrauer_one_third_mem_torsion
      · by_cases hv5 : v = sBrauerRatPlaceFive
        · simp only [f, hv5, sBrauerRatPlaceThree_ne_five.symm, ↓reduceIte]
          exact AddSubgroup.torsionBy.nsmul_iff.mp sBrauer_neg_one_third_mem_torsion
        · simp [f, hv3, hv5]
    · rw [map_nsmul, hx_inf w, smul_zero]
  have hx_mem : x ∈ sBrauerTorsion ℚ sBrauerRatThreeFiveFinset 3 := by
    rw [mem_sBrauerTorsion_iff]
    refine ⟨fun v hv ↦ ?_, hx3⟩
    rw [hx_fin v]
    exact hfS v hv
  refine ⟨⟨x, hx_mem⟩, ?_, ?_⟩
  · change finiteInvAt ℚ sBrauerRatPlaceThree x = _
    rw [hx_fin]
    simp [f]
  · change finiteInvAt ℚ sBrauerRatPlaceFive x = _
    rw [hx_fin]
    simp [f, sBrauerRatPlaceThree_ne_five.symm]

/-- **Concrete Witness 1**: the `3`-torsion Brauer class in
$\mathrm{Br}_{\{v_3, v_5\}}(\mathbb{Q})[3]$ with local invariants $+1/3$ at $v_3$ and $-1/3$ at
$v_5$. -/
def sBrauerRatCubicWitness : sBrauerTorsion ℚ sBrauerRatThreeFiveFinset 3 :=
  exists_sBrauerRatCubicWitness.choose

@[simp]
theorem finiteInvAt_sBrauerRatCubicWitness_three :
    finiteInvAt ℚ sBrauerRatPlaceThree (sBrauerRatCubicWitness : Br ℚ) =
      ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) :=
  exists_sBrauerRatCubicWitness.choose_spec.1

@[simp]
theorem finiteInvAt_sBrauerRatCubicWitness_five :
    finiteInvAt ℚ sBrauerRatPlaceFive (sBrauerRatCubicWitness : Br ℚ) =
      ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) :=
  exists_sBrauerRatCubicWitness.choose_spec.2

/-- The cubic Brauer witness in $\mathrm{Br}_{\{v_3, v_5\}}(\mathbb{Q})[3]$ is non-zero. -/
theorem sBrauerRatCubicWitness_ne_zero : sBrauerRatCubicWitness ≠ 0 := by
  intro h0
  have hinv := congrArg (fun z : sBrauerTorsion ℚ sBrauerRatThreeFiveFinset 3 ↦
    finiteInvAt ℚ sBrauerRatPlaceThree (z : Br ℚ)) h0
  rw [finiteInvAt_sBrauerRatCubicWitness_three, AddSubgroup.coe_zero, map_zero] at hinv
  exact sBrauer_one_third_ne_zero hinv

/-- Exact cardinality $\lvert \mathrm{Br}_{\{v_3, v_5\}}(\mathbb{Q})[3] \rvert = 3$. -/
theorem natCard_sBrauerTorsion_rat_three_five :
    Nat.card (sBrauerTorsion ℚ sBrauerRatThreeFiveFinset 3) = 3 := by
  have hne : sBrauerRatThreeFiveFinset.Nonempty := ⟨sBrauerRatPlaceThree, by simp⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  rw [natCard_sBrauerTorsion_of_nonempty_of_odd ℚ hne hodd, card_sBrauerRatThreeFiveFinset]
  norm_num

/-- **Concrete Witness 2 (Odd Prime-Power Single-Place Vanishing over $\mathbb{Q}$)**: for every
odd prime `ℓ ≠ 2` and `n : ℕ`, $H^2_{\{v_\ell\}}(\mathbb{Q}, \mu_{\ell^n})$ is trivial. -/
theorem subsingleton_unramifiedOutsideH2Kummer_rat_singleton_odd_prime_pow
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (n : ℕ) :
    Subsingleton (unramifiedOutsideH2Kummer ℚ {sBrauerRatPrimePlace ℓ hℓ} (ℓ ^ n)) :=
  subsingleton_unramifiedOutsideH2Kummer_singleton_of_odd ℚ (sBrauerRatPrimePlace ℓ hℓ)
    (hℓ.odd_of_ne_two hℓ2).pow

/-- Companion Brauer vanishing: $\mathrm{Br}_{\{v_\ell\}}(\mathbb{Q})[\ell^n]$ is trivial for every
odd prime `ℓ ≠ 2` and `n : ℕ`. -/
theorem subsingleton_sBrauerTorsion_rat_singleton_odd_prime_pow
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (n : ℕ) :
    Subsingleton (sBrauerTorsion ℚ {sBrauerRatPrimePlace ℓ hℓ} (ℓ ^ n)) :=
  subsingleton_sBrauerTorsion_singleton_of_odd ℚ (sBrauerRatPrimePlace ℓ hℓ)
    (hℓ.odd_of_ne_two hℓ2).pow

private lemma sBrauer_half_mem_torsion_two :
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∈
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((2 : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← AddCircle.coe_nsmul]
  have hmul : 2 • (1 / 2 : ℚ) = (1 : ℚ) := by norm_num
  rw [hmul, AddCircle.coe_period]

private lemma sBrauer_half_ne_zero :
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  have heq : ZMod.toRatAddCircle 2 (1 : ZMod 2) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    simpa using ZMod.toRatAddCircle_natCast 2 1
  rw [← heq, ne_eq, ZMod.toRatAddCircle_eq_zero]
  decide

private lemma sBrauer_exists_real_finite_quaternion (K : Type) [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal) :
    ∃ q : sBrauerTorsion K {v₀} 2,
      finiteInvAt K v₀ (q : Br K) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      ∀ w : InfinitePlace K, w = w₀ →
        infiniteInvAt K w (q : Br K) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ) :=
    fun v ↦ if v = v₀ then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0
  let g : InfinitePlace K → AddCircle (1 : ℚ) :=
    fun w ↦ if w = w₀ then ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) else 0
  have hfS : ∀ v ∉ ({v₀} : Finset (HeightOneSpectrum (𝓞 K))), f v = 0 := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    simp [f, hv]
  have hgr : ∀ w : InfinitePlace K, w.IsReal →
      g w ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2 := by
    intro w _
    dsimp only [g]
    split_ifs
    · exact sBrauer_half_mem_torsion_two
    · exact zero_mem _
  have hgc : ∀ w : InfinitePlace K, w.IsComplex → g w = 0 := by
    intro w hwc
    have hne : w ≠ w₀ := fun hww₀ ↦ by
      rw [hww₀] at hwc
      exact InfinitePlace.not_isReal_iff_isComplex.mpr hwc hw₀
    simp [g, hne]
  have hsum : ∑ v ∈ ({v₀} : Finset (HeightOneSpectrum (𝓞 K))), f v +
      ∑ w : InfinitePlace K, g w = 0 := by
    rw [Finset.sum_singleton]
    have hg_sum : ∑ w : InfinitePlace K, g w = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [Finset.sum_eq_single w₀]
      · simp [g]
      · intro w _ hne
        simp [g, hne]
      · intro habs
        exact absurd (Finset.mem_univ w₀) habs
    have hf0 : f v₀ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by simp [f]
    rw [hf0, hg_sum, ← AddCircle.coe_add]
    have hq : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℚ) := by norm_num
    rw [hq, AddCircle.coe_period]
  obtain ⟨q, hq_fin, hq_inf⟩ := exists_br_of_sum_eq_zero K {v₀} f hfS g hgr hgc hsum
  have h2q : 2 • q = 0 := by
    refine sBrauer_eq_zero_of_local_inv_eq_zero K (fun v ↦ ?_) (fun w ↦ ?_)
    · rw [map_nsmul, hq_fin v]
      dsimp only [f]
      split_ifs
      · exact AddSubgroup.torsionBy.nsmul_iff.mp sBrauer_half_mem_torsion_two
      · exact smul_zero 2
    · rw [map_nsmul, hq_inf w]
      dsimp only [g]
      split_ifs
      · exact AddSubgroup.torsionBy.nsmul_iff.mp sBrauer_half_mem_torsion_two
      · exact smul_zero 2
  have hq_mem : q ∈ sBrauerTorsion K {v₀} 2 := by
    rw [mem_sBrauerTorsion_iff]
    refine ⟨fun v hv ↦ ?_, h2q⟩
    rw [hq_fin v]
    exact hfS v hv
  refine ⟨⟨q, hq_mem⟩, ?_, fun w hw ↦ ?_⟩
  · change finiteInvAt K v₀ q = _
    rw [hq_fin v₀]
    simp [f]
  · change infiniteInvAt K w q = _
    rw [hq_inf w]
    simp [g, hw]

/-- Existence of the Hamilton quaternion Brauer class $q_2 \in \mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2]$
with local invariants $1/2$ at $v_2$ and $1/2$ at every infinite place of $\mathbb{Q}$. -/
theorem exists_sBrauerRatHamiltonClass :
    ∃ q₂ : sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2,
      finiteInvAt ℚ sBrauerRatPlaceTwo (q₂ : Br ℚ) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      ∀ w : InfinitePlace ℚ,
        infiniteInvAt ℚ w (q₂ : Br ℚ) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨q₂, hfin, hinf⟩ := sBrauer_exists_real_finite_quaternion ℚ sBrauerRatPlaceTwo
    Rat.infinitePlace Rat.isReal_infinitePlace
  exact ⟨q₂, hfin, fun w ↦ hinf w (Subsingleton.elim w Rat.infinitePlace)⟩

/-- **$\ell = 2$ Sharpness Witness (Hamilton Quaternion Class $q_2$)**: the unique non-zero class
in $\mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2]$, having local invariants $1/2$ at $v_2$ and $1/2$ at
$w_\infty$. -/
@[expose]
def sBrauerRatHamiltonClass : sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2 :=
  exists_sBrauerRatHamiltonClass.choose

@[simp]
theorem finiteInvAt_sBrauerRatHamiltonClass_two :
    finiteInvAt ℚ sBrauerRatPlaceTwo (sBrauerRatHamiltonClass : Br ℚ) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
  exists_sBrauerRatHamiltonClass.choose_spec.1

theorem finiteInvAt_sBrauerRatHamiltonClass_of_ne {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ sBrauerRatPlaceTwo) :
    finiteInvAt ℚ v (sBrauerRatHamiltonClass : Br ℚ) = 0 :=
  ((mem_sBrauerTorsion_iff ℚ).mp sBrauerRatHamiltonClass.2).1 v
    (fun hm ↦ hv (Finset.mem_singleton.mp hm))

@[simp]
theorem infiniteInvAt_sBrauerRatHamiltonClass (w : InfinitePlace ℚ) :
    infiniteInvAt ℚ w (sBrauerRatHamiltonClass : Br ℚ) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
  exists_sBrauerRatHamiltonClass.choose_spec.2 w

/-- Uniqueness of the Hamilton quaternion Brauer class in `Br ℚ` by its local invariants. -/
theorem eq_sBrauerRatHamiltonClass_of_local_inv {x : Br ℚ}
    (hfin2 : finiteInvAt ℚ sBrauerRatPlaceTwo x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)))
    (hfin_other : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ sBrauerRatPlaceTwo → finiteInvAt ℚ v x = 0)
    (hinf : infiniteInvAt ℚ Rat.infinitePlace x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) :
    x = (sBrauerRatHamiltonClass : Br ℚ) := by
  rw [← sub_eq_zero]
  refine sBrauer_eq_zero_of_local_inv_eq_zero ℚ (fun v ↦ ?_) (fun w ↦ ?_)
  · rw [map_sub]
    by_cases hv : v = sBrauerRatPlaceTwo
    · rw [hv, hfin2, finiteInvAt_sBrauerRatHamiltonClass_two, sub_self]
    · rw [hfin_other v hv, finiteInvAt_sBrauerRatHamiltonClass_of_ne hv, sub_zero]
  · have hw : w = Rat.infinitePlace := Subsingleton.elim w Rat.infinitePlace
    rw [hw, map_sub, hinf, infiniteInvAt_sBrauerRatHamiltonClass, sub_self]

/-- The Hamilton quaternion class $q_2 \in \mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2]$ is non-zero. -/
theorem sBrauerRatHamiltonClass_ne_zero : sBrauerRatHamiltonClass ≠ 0 := by
  intro h0
  have hinv := congrArg (fun z : sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2 ↦
    finiteInvAt ℚ sBrauerRatPlaceTwo (z : Br ℚ)) h0
  rw [finiteInvAt_sBrauerRatHamiltonClass_two, AddSubgroup.coe_zero, map_zero] at hinv
  exact sBrauer_half_ne_zero hinv

/-- **Sharpness of `Odd m` at $\ell = 2$**: $\mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2]$ is NOT a
subsingleton. -/
theorem not_subsingleton_sBrauerTorsion_rat_two :
    ¬ Subsingleton (sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2) :=
  fun hsub ↦ sBrauerRatHamiltonClass_ne_zero (hsub.elim sBrauerRatHamiltonClass 0)

/-- Companion Kummer sharpness: $H^2_{\{v_2\}}(\mathbb{Q}, \mu_2)$ is NOT a subsingleton. -/
theorem not_subsingleton_unramifiedOutsideH2Kummer_rat_two :
    ¬ Subsingleton (unramifiedOutsideH2Kummer ℚ {sBrauerRatPlaceTwo} 2) :=
  fun hsub ↦ not_subsingleton_sBrauerTorsion_rat_two
    (unramifiedOutsideH2KummerEquiv ℚ {sBrauerRatPlaceTwo} 2
      (by decide)).symm.injective.subsingleton

/-- Exact cardinality $\lvert \mathrm{Br}_{\{v_2\}}(\mathbb{Q})[2] \rvert = 2$. -/
theorem natCard_sBrauerTorsion_rat_two :
    Nat.card (sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2) = 2 := by
  let φ : sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2 →+
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) ((2 : ℕ) : ℤ) :=
    { toFun := fun x ↦ ⟨finiteInvAt ℚ sBrauerRatPlaceTwo x.1,
        finiteInvAt_mem_torsionBy_of_mem_sBrauerTorsion ℚ x.2 sBrauerRatPlaceTwo⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  have hφ : Function.Bijective φ :=
    ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ Subtype.ext <| by
      have hx2 : finiteInvAt ℚ sBrauerRatPlaceTwo x.1 = 0 := congrArg Subtype.val hx
      refine sBrauer_eq_zero_of_local_inv_eq_zero ℚ (fun v ↦ ?_) (fun w ↦ ?_)
      · by_cases hv : v = sBrauerRatPlaceTwo
        · rwa [hv]
        · exact ((mem_sBrauerTorsion_iff ℚ).mp x.2).1 v
            (fun hm ↦ hv (Finset.mem_singleton.mp hm))
      · have hsum := sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero ℚ
          ((mem_sBrauerTorsion_iff ℚ).mp x.2).1
        rw [Finset.sum_singleton, hx2, zero_add,
          Fintype.sum_unique (fun u ↦ infiniteInvAt ℚ u x.1)] at hsum
        have hw : w = Rat.infinitePlace := Subsingleton.elim w Rat.infinitePlace
        rwa [hw],
      fun u ↦ by
        obtain ⟨z, rfl⟩ := (sBrauerZModEquivTorsion 2 (by decide)).surjective u
        have hlt : z.val < 2 := ZMod.val_lt z
        rcases (by omega : z.val = 0 ∨ z.val = 1) with hz0 | hz1
        · have hz_eq : z = 0 := (ZMod.val_eq_zero z).mp hz0
          rw [hz_eq, map_zero]
          exact ⟨0, map_zero φ⟩
        · have hz_eq : z = 1 := by
            rw [← ZMod.natCast_zmod_val z, hz1]
            rfl
          rw [hz_eq]
          refine ⟨sBrauerRatHamiltonClass, Subtype.ext ?_⟩
          rw [coe_sBrauerZModEquivTorsion_apply]
          change finiteInvAt ℚ sBrauerRatPlaceTwo (sBrauerRatHamiltonClass : Br ℚ) =
            ZMod.toRatAddCircle 2 (1 : ZMod 2)
          rw [finiteInvAt_sBrauerRatHamiltonClass_two]
          simpa using (ZMod.toRatAddCircle_natCast 2 1).symm⟩
  exact (Nat.card_congr (Equiv.ofBijective φ hφ)).trans (natCard_torsionBy_ratAddCircle (by decide))

/-- **Exact Single-Prime Vanishing Criterion over Arbitrary Number Fields**: for any number field
`K`, finite place `v₀`, and `m : ℕ`, `sBrauerTorsion K {v₀} m` vanishes (`Subsingleton`) iff either
`m` is odd or every infinite place of `K` is complex. -/
theorem subsingleton_sBrauerTorsion_singleton_iff (K : Type) [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    Subsingleton (sBrauerTorsion K {v₀} m) ↔ Odd m ∨ ∀ w : InfinitePlace K, w.IsComplex := by
  constructor
  · intro hsub
    by_contra hnot
    push Not at hnot
    obtain ⟨hnot_odd, w₀, hw₀_nc⟩ := hnot
    have hdvd : 2 ∣ m := even_iff_two_dvd.mp hnot_odd
    have hw₀_real : w₀.IsReal := by
      rcases w₀.isReal_or_isComplex with hr | hc
      · exact hr
      · exact absurd hc hw₀_nc
    obtain ⟨q, hq_fin, _⟩ := sBrauer_exists_real_finite_quaternion K v₀ w₀ hw₀_real
    have hq_mem : (q : Br K) ∈ sBrauerTorsion K {v₀} m :=
      sBrauerTorsion_mono_dvd K {v₀} hdvd q.2
    have hq0 : (q : Br K) = 0 := congrArg Subtype.val (hsub.elim ⟨q.1, hq_mem⟩ 0)
    rw [hq0, map_zero] at hq_fin
    exact sBrauer_half_ne_zero hq_fin.symm
  · rintro (hodd | hcomplex)
    · exact subsingleton_sBrauerTorsion_singleton_of_odd K v₀ hodd
    · have : Subsingleton (sBrauerZeroSumTuple ({v₀} : Finset (HeightOneSpectrum (𝓞 K))) m) :=
        subsingleton_sBrauerZeroSumPi_of_card_le_one (by simp) _
      exact (sBrauerTorsionEquivZeroSumOfTotallyComplex K {v₀} m hcomplex).injective.subsingleton

end ConcreteWitnessesAndSharpness

end

end PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
