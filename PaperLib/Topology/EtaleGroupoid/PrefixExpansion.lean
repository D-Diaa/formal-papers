module

public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import Mathlib.Algebra.Free

import PaperLib.GroupTheory.Semigroup.InverseQuotient

/-!
# Buss–Exel Prefix Expansions of Inverse Semigroups

This module constructs the Buss–Exel prefix expansion $\mathcal{S}_{\mathcal{A}}$
(`InverseSemigroup.PrefixExpansion A`) of an arbitrary inverse semigroup $\mathcal{A}$ (Buss–Exel
2012, Section 2; Lawson–Margolis–Steinberg 2006) without requiring decidable equality on
$\mathcal{A}$, and develops its normal form, universal mapping property, generator-and-relations
presentation, and $E$-unitary characterization:

1. **Normal-form carrier and inverse semigroup structure (`InverseSemigroup.PrefixExpansion`)**:
   pairs $(F, a)$ with $F \subseteq \mathcal{A}$ finite, $a, a a^* \in F$, and $c c^* = a a^*$ for
   all $c \in F$, under $(F, a)(G, b) = (e F \cup a G, a b)$ ($e = a b (a b)^*$) and
   $(F, a)^* = (a^* F, a^*)$, with $(F, a)(F, a)^* = (F, a a^*)$, idempotent criterion
   $a \in E(\mathcal{A})$, and natural order $(F, a) \le (G, b) \iff a \le b \land (a a^*) G
   \subseteq F$.
2. **Canonical generators, projection, generating idempotents, and normal form**:
   `PrefixExpansion.of`, `PrefixExpansion.proj`, `PrefixExpansion.eps`, and
   `PrefixExpansion.listEpsMul`, proving generator relations, idempotent absorption, commutation,
   and normal-form existence and uniqueness.
3. **Buss–Exel maps, universal property, and abstract presentation**:
   `PrefixExpansion.IsBussExelMap`, equivalence with `InverseSemigroup.IsStrongPremorphism`,
   `PrefixExpansion.lift`, `PrefixExpansion.liftEquiv`,
   `PrefixExpansion.strongPremorphismEquivMulHom`, and
   `InverseSemigroup.prefixPresentationMulEquiv`.
4. **Minimum group congruence, $E$-unitarity, and `[Nontrivial]` witnesses**:
   `PrefixExpansion.minGroupCon_iff`, `PrefixExpansion.maxGroupQuotientMulEquiv`,
   `PrefixExpansion.isEUnitary_iff`, and witnesses on `Semigroup.BicyclicMonoid` and
   `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`.

## Main declarations

- `InverseSemigroup.PrefixExpansion`, `InverseSemigroup.PrefixExpansion.instSemigroup`,
  `InverseSemigroup.PrefixExpansion.instStarMul`,
  `InverseSemigroup.PrefixExpansion.instInverseSemigroup`,
  `InverseSemigroup.PrefixExpansion.mem_idempotents_iff`,
  `InverseSemigroup.PrefixExpansion.naturalLE_iff`.
- `InverseSemigroup.PrefixExpansion.of`, `InverseSemigroup.PrefixExpansion.proj`,
  `InverseSemigroup.PrefixExpansion.eps`, `InverseSemigroup.PrefixExpansion.listEpsMul`,
  `InverseSemigroup.PrefixExpansion.eq_listEpsMul`,
  `InverseSemigroup.PrefixExpansion.listEpsMul_eq_iff`.
- `InverseSemigroup.PrefixExpansion.IsBussExelMap`,
  `InverseSemigroup.PrefixExpansion.isBussExelMap_iff_isStrongPremorphism`,
  `InverseSemigroup.PrefixExpansion.lift`, `InverseSemigroup.PrefixExpansion.hom_ext`,
  `InverseSemigroup.PrefixExpansion.liftEquiv`,
  `InverseSemigroup.PrefixExpansion.strongPremorphismEquivMulHom`.
- `InverseSemigroup.PrefixRel`, `InverseSemigroup.prefixCon`,
  `InverseSemigroup.PrefixPresentation`, `InverseSemigroup.prefixPresentationMulEquiv`.
- `InverseSemigroup.PrefixExpansion.minGroupCon_iff`,
  `InverseSemigroup.PrefixExpansion.maxGroupQuotientMulEquiv`,
  `InverseSemigroup.PrefixExpansion.isEUnitary_iff`.
-/

@[expose] public section

namespace InverseSemigroup

/-! ### 1. Carrier, Multiplication, Involution, and Inverse Semigroup Structure -/

/-- **Buss–Exel prefix expansion** $\mathcal{S}_{\mathcal{A}}$ of an inverse semigroup
$\mathcal{A}$: pairs $(F, a)$ where $F \subseteq \mathcal{A}$ is a finite subset containing $a$ and
$a a^*$ such that $c c^* = a a^*$ for every $c \in F$. -/
@[ext] structure PrefixExpansion (A : Type*) [InverseSemigroup A] where
  /-- The finite subset component $F \subseteq \mathcal{A}$. -/
  subset : Finset A
  /-- The underlying element component $a \in \mathcal{A}$. -/
  val : A
  /-- The element `val` belongs to `subset`. -/
  val_mem : val ∈ subset
  /-- The range idempotent `val * star val` belongs to `subset`. -/
  range_mem : val * star val ∈ subset
  /-- Every element $c \in F$ shares the range idempotent $c c^* = a a^*$. -/
  mul_star_eq : ∀ ⦃c : A⦄, c ∈ subset → c * star c = val * star val

namespace PrefixExpansion

section AlgebraicStructure

variable {A : Type*} [InverseSemigroup A]

/-- Left multiplication by `x.val * star x.val` fixes every element of `x.subset`. -/
theorem range_mul_mem_eq {x : PrefixExpansion A} {c : A} (hc : c ∈ x.subset) :
    (x.val * star x.val) * c = c := by
  rw [← x.mul_star_eq hc, InverseSemigroup.mul_star_mul_self]

private lemma range_comm (a b : A) : (a * star a) * (b * star b) = (b * star b) * (a * star a) :=
  InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents a)
    (mul_star_self_mem_idempotents b)

private lemma mul_range_mul_range (a b : A) :
    (a * b * star (a * b)) * (a * star a) = a * b * star (a * b) := by
  calc (a * b * star (a * b)) * (a * star a)
      = a * ((b * star b) * (star a * a)) * star a := by simp only [star_mul, mul_assoc]
    _ = a * ((star a * a) * (b * star b)) * star a := by
          rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents b)
            (star_mul_self_mem_idempotents a)]
    _ = (a * star a * a) * b * star b * star a := by simp only [mul_assoc]
    _ = a * b * star (a * b) := by
          rw [InverseSemigroup.mul_star_mul_self]; simp only [star_mul, mul_assoc]

private lemma triple_range_mul_eq (a b g d : A) :
    (a * b * g * star (a * b * g)) * (a * d) = a * ((b * g * star (b * g)) * d) := by
  let e₂ : A := b * g * star (b * g)
  calc (a * b * g * star (a * b * g)) * (a * d)
      = a * (e₂ * (star a * a)) * d := by dsimp only [e₂]; simp only [star_mul, mul_assoc]
    _ = a * ((star a * a) * e₂) * d := by
          rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents (b * g))
            (star_mul_self_mem_idempotents a)]
    _ = a * (e₂ * d) := by
          rw [← mul_assoc a (star a * a) e₂, ← mul_assoc a (star a) a,
            InverseSemigroup.mul_star_mul_self, mul_assoc]

private lemma idempotent_mul_range_of_eq {f x c : A} (hf : f ∈ idempotents A)
    (hfc : f = c * star c) (hc : c = f * x) : f * (x * star x) = f := by
  calc f * (x * star x) = (f * f) * (x * star x) := by
          rw [InverseSemigroup.mem_idempotents_iff.mp hf]
    _ = (f * x) * star (f * x) := by
          rw [mul_assoc f f, InverseSemigroup.comm_of_idempotent hf
            (mul_star_self_mem_idempotents x), star_mul,
            star_eq_self_of_mem_idempotents hf]; simp only [mul_assoc]
    _ = f := by rw [← hc, ← hfc]

/-- Multiplication in `PrefixExpansion A`: $(F, a)(G, b) = (e F \cup a G, a b)$
where $e = a b (a b)^*$. -/
noncomputable instance instMul : Mul (PrefixExpansion A) where
  mul x y :=
    let _ := Classical.decEq A
    let e : A := x.val * y.val * star (x.val * y.val)
    { subset := x.subset.image (e * ·) ∪ y.subset.image (x.val * ·)
      val := x.val * y.val
      val_mem := Finset.mem_union_right _ (Finset.mem_image_of_mem _ y.val_mem)
      range_mem := by
        exact Finset.mem_union_left _ <| Finset.mem_image.mpr
          ⟨x.val * star x.val, x.range_mem, mul_range_mul_range x.val y.val⟩
      mul_star_eq := by
        intro u hu
        rcases Finset.mem_union.mp hu with hleft | hright
        · rcases Finset.mem_image.mp hleft with ⟨c, hc, rfl⟩
          have he : e ∈ idempotents A := mul_star_self_mem_idempotents (x.val * y.val)
          calc (e * c) * star (e * c) = e * (c * star c) * e := by
                rw [star_mul, star_eq_self_of_mem_idempotents he]; simp only [mul_assoc]
            _ = (e * (x.val * star x.val)) * e := by rw [x.mul_star_eq hc, mul_assoc]
            _ = e := by rw [mul_range_mul_range, InverseSemigroup.mem_idempotents_iff.mp he]
        · rcases Finset.mem_image.mp hright with ⟨d, hd, rfl⟩
          calc (x.val * d) * star (x.val * d) = x.val * (d * star d) * star x.val := by
                simp only [star_mul, mul_assoc]
            _ = e := by rw [y.mul_star_eq hd]; dsimp only [e]; simp only [star_mul, mul_assoc] }

/-- The element component of a product in `PrefixExpansion A` is the product of components. -/
@[simp, grind =] lemma mul_val (x y : PrefixExpansion A) : (x * y).val = x.val * y.val := rfl

/-- Membership criterion for `(x * y).subset` in `PrefixExpansion A`. -/
@[simp, grind =] theorem mem_mul_subset_iff {x y : PrefixExpansion A} {u : A} :
    u ∈ (x * y).subset ↔
      (∃ c ∈ x.subset, (x.val * y.val * star (x.val * y.val)) * c = u) ∨
        (∃ d ∈ y.subset, x.val * d = u) := by
  classical
  change u ∈ x.subset.image ((x.val * y.val * star (x.val * y.val)) * ·) ∪
    y.subset.image (x.val * ·) ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]

/-- Explicit formula for `(x * y).subset` whenever `[DecidableEq A]` is available. -/
lemma mul_subset [DecidableEq A] (x y : PrefixExpansion A) :
    (x * y).subset =
      x.subset.image (fun c ↦ (x.val * y.val * star (x.val * y.val)) * c) ∪
        y.subset.image (x.val * ·) :=
  Finset.ext fun _ ↦ by
    rw [mem_mul_subset_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]

/-- `Semigroup` structure on `PrefixExpansion A`. -/
noncomputable instance instSemigroup : Semigroup (PrefixExpansion A) where
  mul_assoc x y z := by
    refine PrefixExpansion.ext (Finset.ext fun u ↦ ?_) (mul_assoc x.val y.val z.val)
    simp only [mem_mul_subset_iff, mul_val]
    constructor
    · rintro (⟨w, hw | hw, rfl⟩ | ⟨k, hk, rfl⟩)
      · rcases hw with ⟨c, hc, rfl⟩
        exact Or.inl ⟨c, hc, by
          rw [← mul_assoc _ _ c, mul_range_mul_range (x.val * y.val) z.val, mul_assoc x.val y.val]⟩
      · rcases hw with ⟨d, hd, rfl⟩
        exact Or.inr ⟨(y.val * z.val * star (y.val * z.val)) * d,
          Or.inl ⟨d, hd, rfl⟩, (triple_range_mul_eq x.val y.val z.val d).symm⟩
      · exact Or.inr ⟨y.val * k, Or.inr ⟨k, hk, rfl⟩, (mul_assoc x.val y.val k).symm⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨w, hw | hw, rfl⟩)
      · exact Or.inl ⟨(x.val * y.val * star (x.val * y.val)) * c, Or.inl ⟨c, hc, rfl⟩, by
          rw [← mul_assoc x.val y.val z.val, ← mul_assoc _ _ c,
            mul_range_mul_range (x.val * y.val) z.val]⟩
      · rcases hw with ⟨d, hd, rfl⟩
        exact Or.inl ⟨x.val * d, Or.inr ⟨d, hd, rfl⟩, triple_range_mul_eq x.val y.val z.val d⟩
      · rcases hw with ⟨k, hk, rfl⟩
        exact Or.inr ⟨k, hk, mul_assoc x.val y.val k⟩

/-- Involution in `PrefixExpansion A`: $(F, a)^* = (a^* F, a^*)$. -/
noncomputable instance instStar : Star (PrefixExpansion A) where
  star x :=
    let _ := Classical.decEq A
    { subset := x.subset.image (star x.val * ·)
      val := star x.val
      val_mem := Finset.mem_image.mpr
        ⟨x.val * star x.val, x.range_mem, by rw [← mul_assoc, star_mul_self_mul_star]⟩
      range_mem := Finset.mem_image.mpr ⟨x.val, x.val_mem, by rw [star_star]⟩
      mul_star_eq := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
        calc (star x.val * c) * star (star x.val * c)
            = (star x.val * x.val * star x.val) * x.val := by
                simp only [star_mul, star_star, mul_assoc]; rw [← mul_assoc c (star c),
                  x.mul_star_eq hc]; simp only [mul_assoc]
          _ = star x.val * star (star x.val) := by rw [star_mul_self_mul_star, star_star] }

/-- The element component of `star x` is `star x.val`. -/
@[simp, grind =] lemma star_val (x : PrefixExpansion A) : (star x).val = star x.val := rfl

private lemma mem_star_subset_iff_exists {x : PrefixExpansion A} {c : A} :
    c ∈ (star x).subset ↔ ∃ d ∈ x.subset, star x.val * d = c := by
  classical change c ∈ x.subset.image (star x.val * ·) ↔ _; exact Finset.mem_image

/-- Membership criterion for `(star x).subset` in `PrefixExpansion A`. -/
@[simp, grind =] theorem mem_star_subset_iff {x : PrefixExpansion A} {c : A} :
    c ∈ (star x).subset ↔ c * star c = star x.val * x.val ∧ x.val * c ∈ x.subset := by
  rw [mem_star_subset_iff_exists]
  refine ⟨?_, fun ⟨hc_eq, hxc⟩ ↦
    ⟨x.val * c, hxc, by rw [← mul_assoc, ← hc_eq, InverseSemigroup.mul_star_mul_self]⟩⟩
  rintro ⟨d, hd, rfl⟩
  have hmul : x.val * (star x.val * d) = d := by rw [← mul_assoc, range_mul_mem_eq hd]
  have hc_mem : star x.val * d ∈ (star x).subset := mem_star_subset_iff_exists.mpr ⟨d, hd, rfl⟩
  exact ⟨by simpa only [star_val, star_star] using (star x).mul_star_eq hc_mem, hmul.symm ▸ hd⟩

/-- Explicit formula for `(star x).subset` whenever `[DecidableEq A]` is available. -/
lemma star_subset [DecidableEq A] (x : PrefixExpansion A) :
    (star x).subset = x.subset.image (star x.val * ·) :=
  Finset.ext fun _ ↦ mem_star_subset_iff_exists.trans Finset.mem_image.symm

private lemma star_mul_range_eq (a b d : A) :
    ((star b * star a) * star (star b * star a)) * (star b * d) = star (a * b) * (a * d) := by
  calc ((star b * star a) * star (star b * star a)) * (star b * d)
      = star b * ((star a * a) * (b * star b)) * d := by simp only [star_mul, star_star, mul_assoc]
    _ = (star b * b * star b) * star a * (a * d) := by
          rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents a)
            (mul_star_self_mem_idempotents b)]; simp only [mul_assoc]
    _ = star (a * b) * (a * d) := by rw [star_mul_self_mul_star, star_mul, mul_assoc]

/-- `StarMul` structure on `PrefixExpansion A`. -/
noncomputable instance instStarMul : StarMul (PrefixExpansion A) where
  star_involutive x := by
    refine PrefixExpansion.ext (Finset.ext fun c ↦ ?_) (star_star x.val)
    rw [mem_star_subset_iff, star_val, star_star]
    refine ⟨fun ⟨hc_eq, hsc⟩ ↦ ?_, fun hc ↦ ⟨x.mul_star_eq hc, ?_⟩⟩
    · have hxc := (mem_star_subset_iff.mp hsc).2
      rwa [← mul_assoc, ← hc_eq, InverseSemigroup.mul_star_mul_self] at hxc
    · exact mem_star_subset_iff_exists.mpr ⟨c, hc, rfl⟩
  star_mul x y := by
    refine PrefixExpansion.ext (Finset.ext fun u ↦ ?_) (star_mul x.val y.val)
    simp only [mem_star_subset_iff_exists, mem_mul_subset_iff, mul_val, star_val]
    have hc_eq : ∀ c : A, star y.val * (star x.val * c) =
        star (x.val * y.val) * ((x.val * y.val * star (x.val * y.val)) * c) := fun c ↦ by
      rw [← mul_assoc (star (x.val * y.val)), ← mul_assoc (star (x.val * y.val)),
        star_mul_self_mul_star, star_mul, mul_assoc]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩, rfl⟩
      · exact Or.inr ⟨star x.val * c, ⟨c, hc, rfl⟩, hc_eq c⟩
      · exact Or.inl ⟨star y.val * d, ⟨d, hd, rfl⟩, star_mul_range_eq x.val y.val d⟩
    · rintro (⟨_, ⟨d, hd, rfl⟩, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
      · exact ⟨x.val * d, Or.inr ⟨d, hd, rfl⟩, (star_mul_range_eq x.val y.val d).symm⟩
      · exact ⟨(x.val * y.val * star (x.val * y.val)) * c, Or.inl ⟨c, hc, rfl⟩, (hc_eq c).symm⟩

/-- The finite subset component of `x * star x` equals `x.subset`. -/
@[simp, grind =] theorem mul_star_self_subset (x : PrefixExpansion A) :
    (x * star x).subset = x.subset := by
  ext u; rw [mem_mul_subset_iff, star_val]
  have hidem := mul_star_self_mem_idempotents x.val
  rw [star_eq_self_of_mem_idempotents hidem, InverseSemigroup.mem_idempotents_iff.mp hidem]
  exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hcu⟩ ↦ hcu ▸ (range_mul_mem_eq hc).symm ▸ hc)
      (fun ⟨d, hd, hdu⟩ ↦ hdu ▸ (mem_star_subset_iff.mp hd).2),
    fun hu ↦ Or.inl ⟨u, hu, range_mul_mem_eq hu⟩⟩

/-- The element component of `x * star x` is `x.val * star x.val`. -/
@[grind =] lemma mul_star_self_val (x : PrefixExpansion A) :
    (x * star x).val = x.val * star x.val := rfl

/-- The finite subset component of `star x * x` equals `(star x).subset`. -/
@[simp, grind =] theorem star_mul_self_subset (x : PrefixExpansion A) :
    (star x * x).subset = (star x).subset := by
  simpa only [star_star] using mul_star_self_subset (star x)

private lemma subset_mul_idempotent_subset {e f : PrefixExpansion A}
    (he : e.val ∈ idempotents A) (hf : f.val ∈ idempotents A) :
    (e * f).subset ⊆ (f * e).subset := fun u hu ↦ by
  have hcomm : e.val * f.val = f.val * e.val := InverseSemigroup.comm_of_idempotent he hf
  have hef : e.val * f.val ∈ idempotents A := mul_mem_idempotents he hf
  have he_s : e.val * star e.val = e.val := by
    rw [star_eq_self_of_mem_idempotents he, InverseSemigroup.mem_idempotents_iff.mp he]
  have hf_s : f.val * star f.val = f.val := by
    rw [star_eq_self_of_mem_idempotents hf, InverseSemigroup.mem_idempotents_iff.mp hf]
  have hef_s : e.val * f.val * star (e.val * f.val) = e.val * f.val := by
    rw [star_eq_self_of_mem_idempotents hef, InverseSemigroup.mem_idempotents_iff.mp hef]
  rw [mem_mul_subset_iff, hef_s] at hu
  rw [mem_mul_subset_iff, ← hcomm, hef_s]
  rcases hu with ⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩
  · exact Or.inr ⟨c, hc, by rw [hcomm, mul_assoc, ← he_s, range_mul_mem_eq hc]⟩
  · exact Or.inl ⟨d, hd, by rw [mul_assoc, ← hf_s, range_mul_mem_eq hd]⟩

/-- `InverseSemigroup` structure on `PrefixExpansion A`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (PrefixExpansion A) where
  mul_star_mul_self x := by
    refine PrefixExpansion.ext (Finset.ext fun u ↦ ?_) (InverseSemigroup.mul_star_mul_self x.val)
    rw [mem_mul_subset_iff, mul_star_self_subset, mul_val, star_val,
      InverseSemigroup.mul_star_mul_self]
    exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hcu⟩ ↦ hcu ▸ (range_mul_mem_eq hc).symm ▸ hc)
        (fun ⟨d, hd, hdu⟩ ↦ hdu ▸ (range_mul_mem_eq hd).symm ▸ hd),
      fun hu ↦ Or.inl ⟨u, hu, range_mul_mem_eq hu⟩⟩
  comm_of_idempotent {e f} he hf := by
    have hev : e.val ∈ idempotents A := congrArg val he
    have hfv : f.val ∈ idempotents A := congrArg val hf
    exact PrefixExpansion.ext
      (Finset.Subset.antisymm (subset_mul_idempotent_subset hev hfv)
        (subset_mul_idempotent_subset hfv hev))
      (InverseSemigroup.comm_of_idempotent hev hfv)

/-- An element of `PrefixExpansion A` is idempotent iff its `.val` component is idempotent. -/
theorem mem_idempotents_iff {x : PrefixExpansion A} :
    x ∈ idempotents (PrefixExpansion A) ↔ x.val ∈ idempotents A := by
  refine ⟨fun hx ↦ congrArg val hx, fun hx ↦ ?_⟩
  have h_eq : x.val * star x.val = x.val := by
    rw [star_eq_self_of_mem_idempotents hx, InverseSemigroup.mem_idempotents_iff.mp hx]
  have hfix : ∀ c ∈ x.subset, x.val * c = c := fun c hc ↦ by
    simpa only [h_eq] using range_mul_mem_eq hc
  have hxs : star x = x := PrefixExpansion.ext (Finset.ext fun u ↦ by
      rw [mem_star_subset_iff_exists, star_eq_self_of_mem_idempotents hx]
      exact ⟨fun ⟨d, hd, hdu⟩ ↦ hdu ▸ (hfix d hd).symm ▸ hd, fun hu ↦ ⟨u, hu, hfix u hu⟩⟩)
    (star_eq_self_of_mem_idempotents hx)
  exact PrefixExpansion.ext (by calc (x * x).subset = (x * star x).subset := by rw [hxs]
    _ = x.subset := mul_star_self_subset x) hx

/-- `IsIdempotentElem` on `PrefixExpansion A` reduces to `IsIdempotentElem` on `A`. -/
@[simp, grind =] theorem isIdempotentElem_iff {x : PrefixExpansion A} :
    IsIdempotentElem x ↔ IsIdempotentElem x.val := mem_idempotents_iff

/-- Characterization of the natural partial order on `PrefixExpansion A`:
$(F, a) \le (G, b) \iff a \le b \land (a a^*) G \subseteq F$. -/
theorem naturalLE_iff {x y : PrefixExpansion A} :
    NaturalLE x y ↔
      NaturalLE x.val y.val ∧ ∀ c ∈ y.subset, (x.val * star x.val) * c ∈ x.subset := by
  have htx : NaturalLE x y ↔ x = x * star x * y := (naturalLE_tfae x y).out 1 3
  have htv : NaturalLE x.val y.val ↔ x.val = x.val * star x.val * y.val :=
    (naturalLE_tfae x.val y.val).out 1 3
  rw [htx, htv]
  refine ⟨fun h ↦ ⟨congrArg val h, fun c hc ↦ ?_⟩, fun ⟨hv, hsub⟩ ↦ ?_⟩
  · rw [show x.subset = (x * star x * y).subset from congrArg subset h]
    exact mem_mul_subset_iff.mpr (Or.inr ⟨c, hc, rfl⟩)
  · refine PrefixExpansion.ext (Finset.ext fun u ↦ ?_) hv
    rw [mem_mul_subset_iff, mul_star_self_subset, mul_val, star_val, ← hv]
    exact ⟨fun hu ↦ Or.inl ⟨u, hu, range_mul_mem_eq hu⟩,
      fun h ↦ h.elim (fun ⟨c, hc, hcu⟩ ↦ hcu ▸ (range_mul_mem_eq hc).symm ▸ hc)
        (fun ⟨d, hd, hdu⟩ ↦ hdu ▸ hsub d hd)⟩

end AlgebraicStructure

/-! ### 2. Canonical Generators `of`, Projection `proj`, Idempotents `eps`, and Normal Form -/

section CanonicalMapsAndNormalForm

variable {A : Type*} [InverseSemigroup A]

/-- Canonical generator $\iota(a) = (\{a, a a^*\}, a) \in \mathcal{S}_{\mathcal{A}}$. -/
noncomputable def of (a : A) : PrefixExpansion A :=
  let _ := Classical.decEq A
  { subset := {a, a * star a}
    val := a
    val_mem := Finset.mem_insert_self a _
    range_mem := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    mul_star_eq := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
      · rfl
      · rw [Finset.mem_singleton.mp hc']
        have hidem := mul_star_self_mem_idempotents a
        rw [star_eq_self_of_mem_idempotents hidem, InverseSemigroup.mem_idempotents_iff.mp hidem] }

/-- The element component of `PrefixExpansion.of a` is `a`. -/
@[simp, grind =] lemma val_of (a : A) : (of a).val = a := rfl

/-- Membership criterion for `(PrefixExpansion.of a).subset`. -/
@[simp, grind =] theorem mem_subset_of_iff {a c : A} :
    c ∈ (of a).subset ↔ c = a ∨ c = a * star a := by
  classical
  change c ∈ ({a, a * star a} : Finset A) ↔ _; rw [Finset.mem_insert, Finset.mem_singleton]

/-- Explicit formula for `(PrefixExpansion.of a).subset` when `[DecidableEq A]` is available. -/
@[simp] lemma subset_of [DecidableEq A] (a : A) : (of a).subset = {a, a * star a} :=
  Finset.ext fun _ ↦ by rw [mem_subset_of_iff, Finset.mem_insert, Finset.mem_singleton]

/-- `PrefixExpansion A` is inhabited whenever `A` is inhabited. -/
noncomputable instance instInhabited [Inhabited A] : Inhabited (PrefixExpansion A) := ⟨of default⟩

/-- `PrefixExpansion A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (PrefixExpansion A) :=
  let ⟨a, b, hne⟩ := exists_pair_ne A; ⟨⟨of a, of b, fun h ↦ hne (congrArg val h)⟩⟩

/-- Involution of a canonical generator: `star (of a) = of (star a)`. -/
@[simp, grind =] theorem star_of (a : A) : star (of a) = of (star a) := by
  refine PrefixExpansion.ext (Finset.ext fun c ↦ ?_) rfl
  simp only [mem_star_subset_iff_exists, val_of, mem_subset_of_iff, star_star]
  exact ⟨fun ⟨d, hd, hdc⟩ ↦ hd.elim (fun hda ↦ Or.inr (hdc.symm.trans (congrArg _ hda)))
      (fun hdar ↦ Or.inl (hdc.symm.trans (by rw [hdar, ← mul_assoc, star_mul_self_mul_star]))),
    fun hc ↦ hc.elim
      (fun hcs ↦ ⟨a * star a, Or.inr rfl, by rw [← mul_assoc, star_mul_self_mul_star, hcs]⟩)
      (fun hcr ↦ ⟨a, Or.inl rfl, hcr.symm⟩)⟩

/-- The canonical generator map `PrefixExpansion.of` is injective. -/
theorem of_injective : Function.Injective (of (A := A)) := fun _ _ h ↦ congrArg val h

/-- Injectivity of `PrefixExpansion.of` as an iff. -/
@[simp, grind =] theorem of_inj {a b : A} : of a = of b ↔ a = b := of_injective.eq_iff

/-- Every element `x : PrefixExpansion A` lies below `of x.val` in the natural partial order. -/
theorem naturalLE_of_val (x : PrefixExpansion A) : NaturalLE x (of x.val) := by
  refine naturalLE_iff.mpr ⟨NaturalLE.refl x.val, fun c hc ↦ ?_⟩
  rcases mem_subset_of_iff.mp hc with rfl | rfl
  · rw [InverseSemigroup.mul_star_mul_self]; exact x.val_mem
  · rw [InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents x.val)]
    exact x.range_mem

/-- Submultiplicativity of `PrefixExpansion.of`: `of a * of b ≤ of (a * b)`. -/
theorem of_mul_of_le (a b : A) : NaturalLE (of a * of b) (of (a * b)) :=
  naturalLE_of_val (of a * of b)

/-- `PrefixExpansion.of` preserves and reflects the natural partial order. -/
@[grind =] theorem of_naturalLE_of_iff {a b : A} :
    NaturalLE (of a) (of b) ↔ NaturalLE a b := by
  rw [naturalLE_iff, val_of, val_of]
  refine ⟨And.left, fun hab ↦ ⟨hab, fun c hc ↦ ?_⟩⟩
  have hab_eq : a = (a * star a) * b := ((naturalLE_tfae a b).out 1 3).mp hab
  rcases mem_subset_of_iff.mp hc with rfl | rfl
  · exact mem_subset_of_iff.mpr (Or.inl hab_eq.symm)
  · exact mem_subset_of_iff.mpr
      (Or.inr (idempotent_mul_range_of_eq (mul_star_self_mem_idempotents a) rfl hab_eq))

/-- `of a` is idempotent in `PrefixExpansion A` if and only if `a` is idempotent in `A`. -/
@[grind =] theorem of_mem_idempotents_iff {a : A} :
    of a ∈ idempotents (PrefixExpansion A) ↔ a ∈ idempotents A := mem_idempotents_iff

/-- Canonical projection homomorphism $q \colon \mathcal{S}_{\mathcal{A}} \to \mathcal{A}$ sending
$(F, a) \mapsto a$. -/
def proj : PrefixExpansion A →ₙ* A where
  toFun := val
  map_mul' _ _ := rfl

/-- Definitional unfolding of `PrefixExpansion.proj`. -/
lemma proj_def : (proj : PrefixExpansion A →ₙ* A) = ⟨val, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `PrefixExpansion.proj`. -/
@[simp, grind =] lemma proj_apply (x : PrefixExpansion A) : proj x = x.val := rfl

/-- `PrefixExpansion.proj` is a left inverse to `PrefixExpansion.of`. -/
@[grind =] lemma proj_of (a : A) : proj (of a) = a := rfl

/-- `PrefixExpansion.proj` commutes with `star`. -/
@[grind =] lemma proj_star (x : PrefixExpansion A) : proj (star x) = star (proj x) := rfl

/-- `PrefixExpansion.proj` preserves the natural partial order. -/
theorem naturalLE_proj_of_naturalLE {x y : PrefixExpansion A} (h : NaturalLE x y) :
    NaturalLE (proj x) (proj y) := (naturalLE_iff.mp h).1

/-- Canonical generating idempotent $\epsilon_a = \iota(a) \iota(a^*) \in
\mathcal{S}_{\mathcal{A}}$. -/
noncomputable def eps (a : A) : PrefixExpansion A := of a * of (star a)

/-- Definitional unfolding of `PrefixExpansion.eps`. -/
lemma eps_def (a : A) : eps a = of a * of (star a) := rfl

/-- The element component of `PrefixExpansion.eps a` is `a * star a`. -/
@[simp, grind =] lemma eps_val (a : A) : (eps a).val = a * star a := rfl

/-- Membership criterion for `(PrefixExpansion.eps a).subset`. -/
@[simp, grind =] theorem mem_eps_subset_iff {a c : A} :
    c ∈ (eps a).subset ↔ c = a ∨ c = a * star a := by
  rw [eps_def, ← star_of, mul_star_self_subset, mem_subset_of_iff]

/-- Explicit formula for `(PrefixExpansion.eps a).subset` when `[DecidableEq A]` is available. -/
@[simp] lemma eps_subset [DecidableEq A] (a : A) : (eps a).subset = {a, a * star a} :=
  Finset.ext fun _ ↦ by rw [mem_eps_subset_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Every `PrefixExpansion.eps a` is an idempotent of `PrefixExpansion A`. -/
theorem eps_mem_idempotents (a : A) : eps a ∈ idempotents (PrefixExpansion A) := by
  rw [eps_def, ← star_of]; exact mul_star_self_mem_idempotents (of a)

/-- Idempotence of `PrefixExpansion.eps a`. -/
@[simp, grind =] theorem eps_mul_self (a : A) : eps a * eps a = eps a := eps_mem_idempotents a

/-- Self-adjointness of `PrefixExpansion.eps a`. -/
@[simp, grind =] theorem star_eps (a : A) : star (eps a) = eps a :=
  star_eq_self_of_mem_idempotents (eps_mem_idempotents a)

/-- Commutativity of generating idempotents: `eps a * eps b = eps b * eps a`. -/
theorem eps_mul_eps_comm (a b : A) : eps a * eps b = eps b * eps a :=
  InverseSemigroup.comm_of_idempotent (eps_mem_idempotents a) (eps_mem_idempotents b)

private lemma exists_list_subset {α : Type*} (S : Finset α) :
    ∃ l : List α, ∀ c : α, c ∈ l ↔ c ∈ S := by
  obtain ⟨k, hk⟩ := Quot.exists_rep S.val
  exact ⟨k, fun _ ↦ by rw [Finset.mem_def, ← hk]; exact Iff.rfl⟩

/-- Ordered normal-form product $\epsilon_{c_1} \cdots \epsilon_{c_n} \iota(a)$ in
`PrefixExpansion A`. -/
noncomputable def listEpsMul (l : List A) (a : A) : PrefixExpansion A :=
  l.foldr (fun c acc ↦ eps c * acc) (of a)

/-- Definitional unfolding of `PrefixExpansion.listEpsMul`. -/
lemma listEpsMul_def (l : List A) (a : A) :
    listEpsMul l a = l.foldr (fun c acc ↦ eps c * acc) (of a) := rfl

/-- Evaluating `listEpsMul` on the empty list returns `of a`. -/
@[simp, grind =] lemma listEpsMul_nil (a : A) : listEpsMul [] a = of a := rfl

/-- Cons step for `listEpsMul`. -/
@[simp, grind =] lemma listEpsMul_cons (c : A) (l : List A) (a : A) :
    listEpsMul (c :: l) a = eps c * listEpsMul l a := rfl

/-- When every $c \in l$ satisfies $c c^* = a a^*$, `(listEpsMul l a).val = a`. -/
theorem val_listEpsMul_of_mul_star_eq {l : List A} {a : A}
    (hl : ∀ c ∈ l, c * star c = a * star a) : (listEpsMul l a).val = a := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    rw [listEpsMul_cons, mul_val, eps_val, hl c List.mem_cons_self,
      ih (fun d hd ↦ hl d (List.mem_cons_of_mem c hd)), InverseSemigroup.mul_star_mul_self]

/-- Membership in `(listEpsMul l a).subset` when every $c \in l$ satisfies $c c^* = a a^*$. -/
theorem mem_listEpsMul_subset_iff_of_mul_star_eq {l : List A} {a u : A}
    (hl : ∀ c ∈ l, c * star c = a * star a) :
    u ∈ (listEpsMul l a).subset ↔ u ∈ l ∨ u = a ∨ u = a * star a := by
  induction l with
  | nil => simp only [listEpsMul_nil, mem_subset_of_iff, List.not_mem_nil, false_or]
  | cons c t ih =>
    have hc : c * star c = a * star a := hl c List.mem_cons_self
    have ht : ∀ d ∈ t, d * star d = a * star a := fun d hd ↦ hl d (List.mem_cons_of_mem c hd)
    have hval_t : (listEpsMul t a).val = a := val_listEpsMul_of_mul_star_eq ht
    have hval_ct : (c * star c) * a = a := by rw [hc, InverseSemigroup.mul_star_mul_self]
    rw [listEpsMul_cons, mem_mul_subset_iff, eps_val, hval_t, hval_ct]
    simp only [mem_eps_subset_iff]
    constructor
    · rintro (⟨k, rfl | rfl, hku⟩ | ⟨d, hd, hdu⟩)
      · rw [← hku, ← hc, InverseSemigroup.mul_star_mul_self]; exact Or.inl List.mem_cons_self
      · rw [← hku, hc, InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents a)]
        exact Or.inr (Or.inr rfl)
      · have hd' : (a * star a) * d = d := by simpa only [hval_t] using range_mul_mem_eq hd
        have hdu' : d = u := by rw [← hdu, hc, hd']
        subst hdu'
        rcases (ih ht).mp hd with hdt | hda | hdr
        · exact Or.inl (List.mem_cons_of_mem c hdt)
        · exact Or.inr (Or.inl hda)
        · exact Or.inr (Or.inr hdr)
    · rintro (hmem | hua | hur)
      · rcases List.mem_cons.mp hmem with rfl | hdt
        · exact Or.inl ⟨u, Or.inl rfl, by rw [← hc, InverseSemigroup.mul_star_mul_self]⟩
        · have hd : u ∈ (listEpsMul t a).subset := (ih ht).mpr (Or.inl hdt)
          exact Or.inr ⟨u, hd, by rw [hc]; simpa only [hval_t] using range_mul_mem_eq hd⟩
      · subst hua; exact Or.inr ⟨u, (ih ht).mpr (Or.inr (Or.inl rfl)), hval_ct⟩
      · subst hur; exact Or.inl ⟨c * star c, Or.inr rfl, by
          rw [hc, InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents a)]⟩

/-- **Normal-form existence**: every `x : PrefixExpansion A` admits a list representation
`x = listEpsMul l x.val` with `∀ c ∈ l, c * star c = x.val * star x.val` and
`∀ c, c ∈ l ↔ c ∈ x.subset`. -/
theorem eq_listEpsMul (x : PrefixExpansion A) :
    ∃ l : List A, (∀ c ∈ l, c * star c = x.val * star x.val) ∧
      (∀ c : A, c ∈ l ↔ c ∈ x.subset) ∧ x = listEpsMul l x.val := by
  obtain ⟨l, hl⟩ := exists_list_subset x.subset
  have hmul : ∀ c ∈ l, c * star c = x.val * star x.val := fun c hc ↦ x.mul_star_eq ((hl c).mp hc)
  refine ⟨l, hmul, hl, PrefixExpansion.ext (Finset.ext fun u ↦ ?_)
    (val_listEpsMul_of_mul_star_eq hmul).symm⟩
  rw [mem_listEpsMul_subset_iff_of_mul_star_eq hmul, hl]
  exact ⟨fun hu ↦ Or.inl hu, fun h ↦ by
    rcases h with hu | rfl | rfl <;> first | exact hu | exact x.val_mem | exact x.range_mem⟩

/-- **Normal-form component recovery**: if `x = listEpsMul l a` with $c c^* = a a^*$ for all
$c \in l$ and $a, a a^* \in l$, then `x.val = a` and `x.subset` has the same elements as `l`. -/
theorem val_and_subset_of_eq_listEpsMul {x : PrefixExpansion A} {l : List A} {a : A}
    (hl : ∀ c ∈ l, c * star c = a * star a) (ha : a ∈ l) (hr : a * star a ∈ l)
    (hx : x = listEpsMul l a) : x.val = a ∧ ∀ c : A, c ∈ x.subset ↔ c ∈ l := by
  subst hx; refine ⟨val_listEpsMul_of_mul_star_eq hl, fun c ↦ ?_⟩
  rw [mem_listEpsMul_subset_iff_of_mul_star_eq hl]
  exact ⟨fun h ↦ by rcases h with hc | rfl | rfl <;> assumption, Or.inl⟩

/-- Under `[DecidableEq A]`, a normal-form factorization recovers `x.subset = l.toFinset`. -/
theorem subset_eq_toFinset_of_eq_listEpsMul [DecidableEq A] {x : PrefixExpansion A} {l : List A}
    {a : A} (hl : ∀ c ∈ l, c * star c = a * star a) (ha : a ∈ l) (hr : a * star a ∈ l)
    (hx : x = listEpsMul l a) : x.subset = l.toFinset := by
  ext c; rw [(val_and_subset_of_eq_listEpsMul hl ha hr hx).2, List.mem_toFinset]

/-- **Normal-form uniqueness**: two normal-form products are equal iff their `.val` components and
generating subsets coincide. -/
theorem listEpsMul_eq_iff {l₁ l₂ : List A} {a₁ a₂ : A}
    (hl₁ : ∀ c ∈ l₁, c * star c = a₁ * star a₁) (ha₁ : a₁ ∈ l₁) (hr₁ : a₁ * star a₁ ∈ l₁)
    (hl₂ : ∀ c ∈ l₂, c * star c = a₂ * star a₂) (ha₂ : a₂ ∈ l₂) (hr₂ : a₂ * star a₂ ∈ l₂) :
    listEpsMul l₁ a₁ = listEpsMul l₂ a₂ ↔ a₁ = a₂ ∧ ∀ c : A, c ∈ l₁ ↔ c ∈ l₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, hmem⟩ ↦ ?_⟩
  · obtain ⟨hv₁, hs₁⟩ := val_and_subset_of_eq_listEpsMul hl₁ ha₁ hr₁ rfl
    obtain ⟨hv₂, hs₂⟩ := val_and_subset_of_eq_listEpsMul hl₂ ha₂ hr₂ h
    exact ⟨hv₁.symm.trans hv₂, fun c ↦ (hs₁ c).symm.trans (hs₂ c)⟩
  · refine PrefixExpansion.ext (Finset.ext fun c ↦ ?_)
      ((val_listEpsMul_of_mul_star_eq hl₁).trans (val_listEpsMul_of_mul_star_eq hl₂).symm)
    rw [mem_listEpsMul_subset_iff_of_mul_star_eq hl₁,
      mem_listEpsMul_subset_iff_of_mul_star_eq hl₂, hmem]

end CanonicalMapsAndNormalForm

/-! ### 3. Defining Relations, Buss–Exel Maps, and Universal Property -/

section BussExelUniversal

variable {A : Type*} [InverseSemigroup A]

/-- Buss–Exel relation `(i)`: $\iota(a^*) \iota(a) \iota(b) = \iota(a^*) \iota(a b)$. -/
theorem of_star_mul_of_mul_of (a b : A) :
    of (star a) * of a * of b = of (star a) * of (a * b) := by
  rw [show of (star a) * of a = eps (star a) by rw [eps_def, star_star]]
  have hval : (star a * a) * b = star a * (a * b) := mul_assoc (star a) a b
  let f : A := (star a * a) * (b * star b)
  have hrange : (star a * (a * b)) * star (star a * (a * b)) = f := by
    calc (star a * (a * b)) * star (star a * (a * b))
        = star a * a * ((b * star b) * (star a * a)) := by
            simp only [star_mul, star_star, mul_assoc]
      _ = f := by
            rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents b)
              (star_mul_self_mem_idempotents a), ← mul_assoc (star a * a) (star a * a),
              InverseSemigroup.mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
  have hfsa : f * star a = star a * (a * b * star (a * b)) := by
    dsimp only [f]; simp only [star_mul, mul_assoc]
  have hfsaa : f * (star a * a) = f := by
    dsimp only [f]
    rw [mul_assoc, InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents b)
      (star_mul_self_mem_idempotents a), ← mul_assoc,
      InverseSemigroup.mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
  refine PrefixExpansion.ext (Finset.ext fun u ↦ ?_)
    (by simp only [mul_val, eps_val, star_star, val_of, mul_assoc])
  simp only [mem_mul_subset_iff, eps_val, val_of, star_star]
  rw [hval, hrange]; simp only [mem_eps_subset_iff, mem_subset_of_iff, star_star]
  constructor
  · rintro (⟨c, rfl | rfl, hcu⟩ | ⟨d, hdb | hdrr, hdu⟩)
    · exact Or.inl ⟨star a, Or.inl rfl, hcu⟩
    · exact Or.inl ⟨star a * a, Or.inr rfl, hcu⟩
    · subst hdb; exact Or.inr ⟨a * d, Or.inl rfl, hval.symm.trans hdu⟩
    · subst hdrr; exact Or.inl ⟨star a * a, Or.inr rfl, hfsaa.trans hdu⟩
  · rintro (⟨c, rfl | rfl, hcu⟩ | ⟨d, hdb | hdrr, hdu⟩)
    · exact Or.inl ⟨star a, Or.inl rfl, hcu⟩
    · exact Or.inl ⟨star a * a, Or.inr rfl, hcu⟩
    · exact Or.inr ⟨b, Or.inl rfl, hval.trans ((congrArg (star a * ·) hdb).symm.trans hdu)⟩
    · exact Or.inl ⟨star a, Or.inl rfl, hfsa.trans ((congrArg (star a * ·) hdrr).symm.trans hdu)⟩

/-- Buss–Exel relation `(ii)`: $\iota(a) \iota(b) \iota(b^*) = \iota(a b) \iota(b^*)$. -/
theorem of_mul_of_mul_of_star (a b : A) :
    of a * of b * of (star b) = of (a * b) * of (star b) := by
  simpa only [star_mul, star_of, star_star, mul_assoc] using
    congrArg star (of_star_mul_of_mul_of (star b) (star a))

/-- Buss–Exel relation `(iii)`: $\iota(a) \iota(a^*) \iota(a) = \iota(a)$. -/
theorem of_mul_of_star_mul_of (a : A) : of a * of (star a) * of a = of a := by
  rw [← star_of, InverseSemigroup.mul_star_mul_self]

/-- A map $\psi \colon \mathcal{A} \to \mathcal{T}$ into a semigroup $\mathcal{T}$ is a
*Buss–Exel map* if it satisfies `(i)` $\psi(a^*) \psi(a) \psi(b) = \psi(a^*) \psi(a b)$,
`(ii)` $\psi(a) \psi(b) \psi(b^*) = \psi(a b) \psi(b^*)$, and
`(iii)` $\psi(a) \psi(a^*) \psi(a) = \psi(a)$. -/
def IsBussExelMap {T : Type*} [Semigroup T] (ψ : A → T) : Prop :=
  (∀ a b : A, ψ (star a) * ψ a * ψ b = ψ (star a) * ψ (a * b)) ∧
    (∀ a b : A, ψ a * ψ b * ψ (star b) = ψ (a * b) * ψ (star b)) ∧
    (∀ a : A, ψ a * ψ (star a) * ψ a = ψ a)

/-- Definitional unfolding of `PrefixExpansion.IsBussExelMap`. -/
lemma isBussExelMap_def {T : Type*} [Semigroup T] (ψ : A → T) :
    IsBussExelMap ψ =
      ((∀ a b : A, ψ (star a) * ψ a * ψ b = ψ (star a) * ψ (a * b)) ∧
        (∀ a b : A, ψ a * ψ b * ψ (star b) = ψ (a * b) * ψ (star b)) ∧
        (∀ a : A, ψ a * ψ (star a) * ψ a = ψ a)) := rfl

/-- Characterization of `PrefixExpansion.IsBussExelMap`. -/
@[simp, grind =] theorem isBussExelMap_iff {T : Type*} [Semigroup T] {ψ : A → T} :
    IsBussExelMap ψ ↔
      (∀ a b : A, ψ (star a) * ψ a * ψ b = ψ (star a) * ψ (a * b)) ∧
        (∀ a b : A, ψ a * ψ b * ψ (star b) = ψ (a * b) * ψ (star b)) ∧
        (∀ a : A, ψ a * ψ (star a) * ψ a = ψ a) := Iff.rfl

/-- The canonical generator map `PrefixExpansion.of` is a Buss–Exel map. -/
theorem isBussExelMap_of : IsBussExelMap (of (A := A)) :=
  ⟨of_star_mul_of_mul_of, of_mul_of_mul_of_star, of_mul_of_star_mul_of⟩

namespace IsBussExelMap

variable {T : Type*} [Semigroup T] {ψ : A → T}

/-- Relation `(i)` for a Buss–Exel map `ψ`. -/
lemma rel_left (hψ : IsBussExelMap ψ) (a b : A) :
    ψ (star a) * ψ a * ψ b = ψ (star a) * ψ (a * b) := hψ.1 a b

/-- Relation `(ii)` for a Buss–Exel map `ψ`. -/
lemma rel_right (hψ : IsBussExelMap ψ) (a b : A) :
    ψ a * ψ b * ψ (star b) = ψ (a * b) * ψ (star b) := hψ.2.1 a b

/-- Relation `(iii)` for a Buss–Exel map `ψ`. -/
lemma mul_star_mul_self (hψ : IsBussExelMap ψ) (a : A) :
    ψ a * ψ (star a) * ψ a = ψ a := hψ.2.2 a

/-- In any semigroup `T`, `ψ a` and `ψ (star a)` are mutually semigroup-inverse. -/
theorem isSemigroupInverse (hψ : IsBussExelMap ψ) (a : A) :
    IsSemigroupInverse (ψ a) (ψ (star a)) :=
  ⟨hψ.mul_star_mul_self a, by simpa only [star_star] using hψ.mul_star_mul_self (star a)⟩

/-- Into any inverse semigroup `U`, a Buss–Exel map automatically preserves `star`. -/
theorem map_star {U : Type*} [InverseSemigroup U] {φ : A → U} (hφ : IsBussExelMap φ) (a : A) :
    φ (star a) = star (φ a) :=
  (isSemigroupInverse_iff_eq_star (φ a) (φ (star a))).mp (hφ.isSemigroupInverse a)

/-- Composing `PrefixExpansion.of` with any semigroup homomorphism yields a Buss–Exel map. -/
theorem of_mulHom (φ : PrefixExpansion A →ₙ* T) : IsBussExelMap (φ ∘ of) :=
  ⟨fun a b ↦ by simp only [Function.comp_apply, ← map_mul, of_star_mul_of_mul_of],
    fun a b ↦ by simp only [Function.comp_apply, ← map_mul, of_mul_of_mul_of_star],
    fun a ↦ by simp only [Function.comp_apply, ← map_mul, of_mul_of_star_mul_of]⟩

/-- Every Buss–Exel map sends idempotents of `A` to idempotents of `T`. -/
theorem map_mem_idempotents (hψ : IsBussExelMap ψ) {e : A} (he : e ∈ idempotents A) :
    ψ e ∈ idempotents T := by
  rw [InverseSemigroup.mem_idempotents_iff]
  have hs : star e = e := star_eq_self_of_mem_idempotents he
  calc ψ e * ψ e = ψ (e * e) * ψ (star e) := by rw [InverseSemigroup.mem_idempotents_iff.mp he, hs]
    _ = ψ e * ψ (star e) * ψ e := by rw [← hψ.rel_right e e, hs]
    _ = ψ e := hψ.mul_star_mul_self e

/-- Left idempotent multiplicativity for a Buss–Exel map: $\psi(e) \psi(a) = \psi(e a)$. -/
theorem map_idempotent_mul (hψ : IsBussExelMap ψ) {e a : A} (he : e ∈ idempotents A) :
    ψ e * ψ a = ψ (e * a) := by
  have hs : star e = e := star_eq_self_of_mem_idempotents he
  have h1 : ψ e * ψ a = ψ e * ψ (e * a) := by
    calc ψ e * ψ a = ψ (star e) * ψ e * ψ a := by
          rw [hs, InverseSemigroup.mem_idempotents_iff.mp (hψ.map_mem_idempotents he)]
      _ = ψ e * ψ (e * a) := by rw [hψ.rel_left e a, hs]
  have hr := hψ.rel_right e (e * a)
  rw [← mul_assoc e e a, InverseSemigroup.mem_idempotents_iff.mp he] at hr
  refine h1.trans (Eq.symm ?_)
  calc ψ (e * a) = (ψ e * ψ (e * a) * ψ (star (e * a))) * ψ (e * a) := by
        rw [hr, hψ.mul_star_mul_self]
    _ = ψ e * ψ (e * a) := by
          simp only [mul_assoc]; rw [← mul_assoc (ψ (e * a)), hψ.mul_star_mul_self]

/-- Right idempotent multiplicativity for a Buss–Exel map: $\psi(a) \psi(e) = \psi(a e)$. -/
theorem map_mul_idempotent (hψ : IsBussExelMap ψ) {a e : A} (he : e ∈ idempotents A) :
    ψ a * ψ e = ψ (a * e) := by
  have hs : star e = e := star_eq_self_of_mem_idempotents he
  have h1 : ψ a * ψ e = ψ (a * e) * ψ e := by
    calc ψ a * ψ e = ψ a * ψ e * ψ (star e) := by
          rw [mul_assoc, hs, InverseSemigroup.mem_idempotents_iff.mp (hψ.map_mem_idempotents he)]
      _ = ψ (a * e) * ψ e := by rw [hψ.rel_right a e, hs]
  have hl := hψ.rel_left (a * e) e
  rw [mul_assoc a e e, InverseSemigroup.mem_idempotents_iff.mp he] at hl
  refine h1.trans (Eq.symm ?_)
  calc ψ (a * e) = ψ (a * e) * (ψ (star (a * e)) * ψ (a * e) * ψ e) := by
        rw [hl, ← mul_assoc, hψ.mul_star_mul_self]
    _ = ψ (a * e) * ψ e := by simp only [← mul_assoc, hψ.mul_star_mul_self]

/-- Prefix factorization $\psi(a)\psi(b) = (\psi(a)\psi(a^*))\psi(a b)$. -/
theorem mul_eq_eps_mul (hψ : IsBussExelMap ψ) (a b : A) :
    ψ a * ψ b = (ψ a * ψ (star a)) * ψ (a * b) := by
  calc ψ a * ψ b = ψ a * (ψ (star a) * ψ a * ψ b) := by
        rw [← mul_assoc, ← mul_assoc, hψ.mul_star_mul_self]
    _ = (ψ a * ψ (star a)) * ψ (a * b) := by rw [hψ.rel_left, ← mul_assoc]

/-- Moving $\psi(a)$ past an idempotent $\psi(d)\psi(d^*)$ in any semigroup `T`. -/
theorem map_mul_eps (hψ : IsBussExelMap ψ) (a d : A) :
    ψ a * (ψ d * ψ (star d)) = (ψ (a * d) * ψ (star (a * d))) * ψ (a * (d * star d)) := by
  calc ψ a * (ψ d * ψ (star d)) = ψ (a * d) * ψ (star d) := by rw [← mul_assoc, hψ.rel_right]
    _ = ψ (a * d) * (ψ (star (a * d)) * ψ (a * d) * ψ (star d)) := by
          rw [← mul_assoc, ← mul_assoc, hψ.mul_star_mul_self]
    _ = (ψ (a * d) * ψ (star (a * d))) * ψ (a * (d * star d)) := by
          rw [hψ.rel_left, mul_assoc a d (star d), ← mul_assoc]

private lemma eps_mul_eps_cross (hψ : IsBussExelMap ψ) (x y : A) :
    (ψ x * ψ (star x)) * (ψ y * ψ (star y)) =
      (ψ ((x * star x) * y) * ψ (star ((x * star x) * y))) *
        (ψ ((y * star y) * x) * ψ (star ((y * star y) * x))) := by
  have hx1 : x * ((star x * y) * star (star x * y)) = (y * star y) * x := by
    calc x * ((star x * y) * star (star x * y))
        = ((x * star x) * (y * star y)) * x := by simp only [star_mul, star_star, mul_assoc]
      _ = (y * star y) * x := by
            rw [range_comm x y, mul_assoc, InverseSemigroup.mul_star_mul_self]
  have hx2 : star x * (y * star y) = star ((y * star y) * x) := by
    rw [star_mul, star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents y)]
  calc (ψ x * ψ (star x)) * (ψ y * ψ (star y))
      = (ψ x * (ψ (star x * y) * ψ (star (star x * y)))) * ψ (star x * (y * star y)) := by
          rw [mul_assoc, hψ.map_mul_eps (star x) y, ← mul_assoc]
    _ = (ψ ((x * star x) * y) * ψ (star ((x * star x) * y))) *
          (ψ ((y * star y) * x) * ψ (star ((y * star y) * x))) := by
          rw [hψ.map_mul_eps x (star x * y), ← mul_assoc x (star x) y, hx1, hx2, mul_assoc]

/-- Commutativity of idempotents $\psi(a)\psi(a^*)$ and $\psi(b)\psi(b^*)$ in any semigroup `T`. -/
theorem eps_comm (hψ : IsBussExelMap ψ) (a b : A) :
    (ψ a * ψ (star a)) * (ψ b * ψ (star b)) = (ψ b * ψ (star b)) * (ψ a * ψ (star a)) := by
  let u : A := (a * star a) * b; let v : A := (b * star b) * a
  have h_fix : ∀ x y : A, (((x * star x) * y) * star ((x * star x) * y)) * ((y * star y) * x) =
      (y * star y) * x := fun x y ↦ by
    have hr : ((x * star x) * y) * star ((x * star x) * y) = (y * star y) * (x * star x) := by
      calc ((x * star x) * y) * star ((x * star x) * y)
          = (x * star x) * ((y * star y) * (x * star x)) := by
              rw [star_mul, star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents x)]
              simp only [mul_assoc]
        _ = (y * star y) * (x * star x) := by
              rw [range_comm y x, ← mul_assoc,
                InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents x),
                range_comm x y]
    calc (((x * star x) * y) * star ((x * star x) * y)) * ((y * star y) * x)
        = (y * star y) * ((x * star x) * (y * star y)) * x := by rw [hr]; simp only [mul_assoc]
      _ = (y * star y) * x := by
            rw [range_comm x y, ← mul_assoc (y * star y),
              InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents y), mul_assoc,
              InverseSemigroup.mul_star_mul_self]
  calc (ψ a * ψ (star a)) * (ψ b * ψ (star b))
      = (ψ u * ψ (star u)) * (ψ v * ψ (star v)) := hψ.eps_mul_eps_cross a b
    _ = (ψ v * ψ (star v)) * (ψ u * ψ (star u)) := by
          rw [hψ.eps_mul_eps_cross u v, h_fix a b, h_fix b a]
    _ = (ψ b * ψ (star b)) * (ψ a * ψ (star a)) := (hψ.eps_mul_eps_cross b a).symm

private def evalList (ψ : A → T) (l : List A) (a : A) : T :=
  l.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a)

private lemma evalList_perm (hψ : IsBussExelMap ψ) {l₁ l₂ : List A} (hp : l₁.Perm l₂) (a : A) :
    l₁.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a) =
      l₂.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a) := by
  induction hp with
  | nil => rfl
  | cons c _ ih => exact congrArg ((ψ c * ψ (star c)) * ·) ih
  | swap c d l => dsimp only [List.foldr_cons]; rw [← mul_assoc, hψ.eps_comm d c, mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma eps_push_evalList (hψ : IsBussExelMap ψ) {c a : A}
    (habs : (ψ c * ψ (star c)) * ψ a = ψ a) (l : List A) :
    (ψ c * ψ (star c)) * evalList ψ l a = evalList ψ l a := by
  induction l with
  | nil => exact habs
  | cons d t ih =>
    change (ψ c * ψ (star c)) * ((ψ d * ψ (star d)) * evalList ψ t a) =
      (ψ d * ψ (star d)) * evalList ψ t a
    rw [← mul_assoc, hψ.eps_comm c d, mul_assoc, ih]

private lemma eps_mul_evalList_of_mem (hψ : IsBussExelMap ψ) {c a : A} {l : List A} (hc : c ∈ l) :
    (ψ c * ψ (star c)) * evalList ψ l a = evalList ψ l a := by
  induction l with
  | nil => cases hc
  | cons d t ih =>
    change (ψ c * ψ (star c)) * ((ψ d * ψ (star d)) * evalList ψ t a) =
      (ψ d * ψ (star d)) * evalList ψ t a
    rcases List.mem_cons.mp hc with rfl | hct
    · rw [← mul_assoc, ← mul_assoc (ψ c * ψ (star c)), hψ.mul_star_mul_self]
    · rw [← mul_assoc, hψ.eps_comm c d, mul_assoc, ih hct]

private lemma evalList_append_cons_comm (hψ : IsBussExelMap ψ) (l₁ l₂ : List A) (c a : A) :
    evalList ψ (l₁ ++ c :: l₂) a = (ψ c * ψ (star c)) * evalList ψ (l₁ ++ l₂) a := by
  induction l₁ with
  | nil => rfl
  | cons d t ih =>
    change (ψ d * ψ (star d)) * evalList ψ (t ++ c :: l₂) a =
      (ψ c * ψ (star c)) * ((ψ d * ψ (star d)) * evalList ψ (t ++ l₂) a)
    rw [ih, ← mul_assoc, hψ.eps_comm d c, mul_assoc]

private lemma evalList_append_comm (hψ : IsBussExelMap ψ) (l₁ l₂ : List A) (a : A) :
    evalList ψ (l₁ ++ l₂) a = evalList ψ (l₂ ++ l₁) a := by
  induction l₂ with
  | nil => simp only [List.append_nil, List.nil_append]
  | cons c t ih => rw [evalList_append_cons_comm hψ l₁ t c a, ih]; rfl

private lemma evalList_append_eq_right (hψ : IsBussExelMap ψ) {l₁ l₂ : List A} {a : A}
    (hsub : ∀ c ∈ l₁, c = a ∨ c = a * star a ∨ c ∈ l₂) :
    evalList ψ (l₁ ++ l₂) a = evalList ψ l₂ a := by
  have habs_a : (ψ a * ψ (star a)) * ψ a = ψ a := hψ.mul_star_mul_self a
  have habs_r : (ψ (a * star a) * ψ (star (a * star a))) * ψ a = ψ a := by
    have he := mul_star_self_mem_idempotents a
    rw [star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp (hψ.map_mem_idempotents he),
      hψ.map_idempotent_mul he, InverseSemigroup.mul_star_mul_self]
  induction l₁ with
  | nil => rfl
  | cons c t ih =>
    change (ψ c * ψ (star c)) * evalList ψ (t ++ l₂) a = evalList ψ l₂ a
    rw [ih (fun d hd ↦ hsub d (List.mem_cons_of_mem c hd))]
    rcases hsub c List.mem_cons_self with rfl | rfl | hmem
    · exact eps_push_evalList hψ habs_a l₂
    · exact eps_push_evalList hψ habs_r l₂
    · exact eps_mul_evalList_of_mem hψ hmem

private lemma evalList_eq_of_mem_iff (hψ : IsBussExelMap ψ) {l₁ l₂ : List A} {a : A}
    (hiff : ∀ c : A, (c = a ∨ c = a * star a ∨ c ∈ l₁) ↔ (c = a ∨ c = a * star a ∨ c ∈ l₂)) :
    evalList ψ l₁ a = evalList ψ l₂ a :=
  (evalList_append_eq_right hψ fun c hc ↦ (hiff c).mpr (Or.inr (Or.inr hc))).symm.trans
    ((evalList_append_comm hψ l₂ l₁ a).trans
      (evalList_append_eq_right hψ fun c hc ↦ (hiff c).mp (Or.inr (Or.inr hc))))

private lemma quot_liftOn_eq_evalList (hψ : IsBussExelMap ψ) (S : Finset A) (l : List A) (a : A)
    {hresp : ∀ l₁ l₂ : List A, l₁.Perm l₂ →
      l₁.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a) =
        l₂.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a)}
    (hiff : ∀ c : A, (c = a ∨ c = a * star a ∨ c ∈ S) ↔ (c = a ∨ c = a * star a ∨ c ∈ l)) :
    Quot.liftOn S.val (fun m ↦ m.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ a)) hresp =
      evalList ψ l a := by
  obtain ⟨k, hk⟩ := Quot.exists_rep S.val; rw [← hk]
  exact evalList_eq_of_mem_iff hψ fun c ↦ by have hc := hiff c; rwa [Finset.mem_def, ← hk] at hc

private lemma psi_w_mul_evalList (hψ : IsBussExelMap ψ) (a b : A) {m : List A}
    (hm : ∀ d ∈ m, d * star d = b * star b) :
    ψ (a * (b * star b)) * evalList ψ m b =
      evalList ψ (m.map (a * ·) ++ [a * (b * star b)]) (a * b) := by
  let w : A := a * (b * star b)
  induction m with
  | nil =>
    change ψ w * ψ b = (ψ w * ψ (star w)) * ψ (a * b)
    have hwb : w * b = a * b := by
      dsimp only [w]; rw [mul_assoc, InverseSemigroup.mul_star_mul_self]
    rw [hψ.mul_eq_eps_mul w b, hwb]
  | cons d t ih =>
    have hd : d * star d = b * star b := hm d List.mem_cons_self
    have hwd : w * d = a * d := by
      dsimp only [w]; rw [mul_assoc, ← hd, InverseSemigroup.mul_star_mul_self]
    have hwdd : w * (d * star d) = w := by
      dsimp only [w]
      rw [hd, mul_assoc, InverseSemigroup.mem_idempotents_iff.mp (mul_star_self_mem_idempotents b)]
    change ψ w * ((ψ d * ψ (star d)) * evalList ψ t b) =
      (ψ (a * d) * ψ (star (a * d))) * evalList ψ (t.map (a * ·) ++ [w]) (a * b)
    rw [← mul_assoc, hψ.map_mul_eps w d, hwd, hwdd, mul_assoc,
      ih (fun k hk ↦ hm k (List.mem_cons_of_mem d hk))]

private lemma psi_mul_evalList (hψ : IsBussExelMap ψ) (a : A) (y : PrefixExpansion A)
    {l₂ : List A} (hl₂ : ∀ d : A, d ∈ l₂ ↔ d ∈ y.subset) :
    ψ a * evalList ψ l₂ y.val = evalList ψ (l₂.map (a * ·)) (a * y.val) := by
  let b : A := y.val; let w : A := a * (b * star b)
  have hb_mem : b * star b ∈ l₂ := (hl₂ (b * star b)).mpr y.range_mem
  have hm : ∀ d ∈ l₂, d * star d = b * star b := fun d hd ↦ y.mul_star_eq ((hl₂ d).mp hd)
  have hbb_idem : (b * star b) * star (b * star b) = b * star b := by
    have he := mul_star_self_mem_idempotents b
    rw [star_eq_self_of_mem_idempotents he, InverseSemigroup.mem_idempotents_iff.mp he]
  calc ψ a * evalList ψ l₂ b
      = ((ψ w * ψ (star w)) * ψ w) * evalList ψ l₂ b := by
          conv_lhs => rw [← eps_mul_evalList_of_mem hψ hb_mem]
          rw [← mul_assoc, hψ.map_mul_eps a (b * star b), hbb_idem]
    _ = evalList ψ (w :: l₂.map (a * ·) ++ [w]) (a * b) := by
          rw [mul_assoc, psi_w_mul_evalList hψ a b hm]; rfl
    _ = evalList ψ (l₂.map (a * ·)) (a * b) := by
          refine evalList_eq_of_mem_iff hψ fun c ↦ ?_
          have hw_in : w ∈ l₂.map (a * ·) := List.mem_map_of_mem (f := (a * ·)) hb_mem
          have hcw : c = w → c ∈ l₂.map (a * ·) := fun h ↦ h ▸ hw_in
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
          tauto

private lemma evalList_mul_evalList_aux (hψ : IsBussExelMap ψ) (a : A) (y : PrefixExpansion A)
    {k l₂ : List A} (hk : ∀ c ∈ k, c * star c = a * star a)
    (hl₂ : ∀ d : A, d ∈ l₂ ↔ d ∈ y.subset) :
    evalList ψ k a * evalList ψ l₂ y.val =
      evalList ψ (k.map ((a * y.val * star (a * y.val)) * ·) ++ l₂.map (a * ·)) (a * y.val) := by
  let b : A := y.val; let e : A := a * b * star (a * b)
  induction k with
  | nil => exact psi_mul_evalList hψ a y hl₂
  | cons c t ih =>
    have hc : c * star c = a * star a := hk c List.mem_cons_self
    have ht : ∀ d ∈ t, d * star d = a * star a := fun d hd ↦ hk d (List.mem_cons_of_mem c hd)
    have hcab : (c * star c) * (a * b) = a * b := by
      rw [hc, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
    let tail : List A := t.map (e * ·) ++ l₂.map (a * ·)
    have hpush : evalList ψ tail (a * b) =
        (ψ (a * b) * ψ (star (a * b))) * evalList ψ tail (a * b) :=
      (eps_push_evalList hψ (hψ.mul_star_mul_self (a * b)) tail).symm
    change ((ψ c * ψ (star c)) * evalList ψ t a) * evalList ψ l₂ b =
      (ψ (e * c) * ψ (star (e * c))) * evalList ψ tail (a * b)
    calc ((ψ c * ψ (star c)) * evalList ψ t a) * evalList ψ l₂ b
        = ((ψ c * ψ (star c)) * (ψ (a * b) * ψ (star (a * b)))) * evalList ψ tail (a * b) := by
            rw [mul_assoc, ih ht]; conv_lhs => rw [hpush]
            rw [← mul_assoc]
      _ = (ψ (e * c) * ψ (star (e * c))) * evalList ψ tail (a * b) := by
            rw [hψ.eps_mul_eps_cross c (a * b), hcab, hψ.eps_comm (a * b) (e * c), mul_assoc,
              ← hpush]

end IsBussExelMap

/-- Left multiplication by an idempotent generator: `of e * of a = of (e * a)`. -/
theorem of_idempotent_mul {e a : A} (he : e ∈ idempotents A) : of e * of a = of (e * a) :=
  isBussExelMap_of.map_idempotent_mul he

/-- Right multiplication by an idempotent generator: `of a * of e = of (a * e)`. -/
theorem of_mul_idempotent {a e : A} (he : e ∈ idempotents A) : of a * of e = of (a * e) :=
  isBussExelMap_of.map_mul_idempotent he

/-- Commutation of a generator `of a` past a generating idempotent `eps d`:
`of a * eps d = eps (a * d) * of (a * (d * star d))`. -/
theorem of_mul_eps (a d : A) : of a * eps d = eps (a * d) * of (a * (d * star d)) :=
  isBussExelMap_of.map_mul_eps a d

/-- Left multiplication of `eps c` by an idempotent generator `of e`:
`of e * eps c = eps (e * c)`. -/
theorem of_idempotent_mul_eps {e c : A} (he : e ∈ idempotents A) :
    of e * eps c = eps (e * c) := by
  have he_star : star e = e := star_eq_self_of_mem_idempotents he
  calc of e * eps c = of e * (of e * eps c) := by
          rw [← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp (of_mem_idempotents_iff.mpr he)]
    _ = (of e * of c) * (of (star c) * of e) := by
          rw [InverseSemigroup.comm_of_idempotent (of_mem_idempotents_iff.mpr he)
            (eps_mem_idempotents c), eps_def]; simp only [mul_assoc]
    _ = of (e * c) * of (star (e * c)) := by
          rw [of_idempotent_mul he, of_mul_idempotent he, star_mul, he_star]
    _ = eps (e * c) := (eps_def (e * c)).symm

/-- Into an inverse semigroup `T`, a map `ψ : A → T` is a Buss–Exel map iff it is a strong
premorphism. -/
theorem isBussExelMap_iff_isStrongPremorphism {T : Type*} [InverseSemigroup T] {ψ : A → T} :
    IsBussExelMap ψ ↔ IsStrongPremorphism ψ := by
  constructor
  · intro hψ
    have hpre : IsPremorphism ψ :=
      ⟨hψ.map_star, fun a b ↦ (exists_idempotent_mul_iff (ψ a * ψ b) (ψ (a * b))).mp
        ⟨ψ a * star (ψ a), mul_star_self_mem_idempotents (ψ a), by
          rw [← hψ.map_star, ← hψ.mul_eq_eps_mul]⟩⟩
    exact ⟨hpre, (hpre.mono_tfae.out 3 1).mp fun s t ↦ by
      rw [← hψ.map_star, ← hψ.mul_eq_eps_mul]⟩
  · intro hS
    have hstrong : ∀ s t : A, ψ s * ψ t = (ψ s * star (ψ s)) * ψ (s * t) :=
      (hS.toIsPremorphism.mono_tfae.out 1 3).mp fun s t hab ↦ hS.mono hab
    have h1 : ∀ a b : A, ψ (star a) * ψ a * ψ b = ψ (star a) * ψ (a * b) := fun a b ↦ by
      rw [mul_assoc, hstrong a b, hS.toIsPremorphism.map_star a, ← mul_assoc,
        ← mul_assoc (star (ψ a)), star_mul_self_mul_star]
    refine ⟨h1, fun a b ↦ ?_, fun a ↦ ?_⟩
    · simpa only [star_mul, ← hS.toIsPremorphism.map_star, star_star, mul_assoc] using
        congrArg star (h1 (star b) (star a))
    · rw [hS.toIsPremorphism.map_star a, InverseSemigroup.mul_star_mul_self]

/-- Universal semigroup homomorphism `PrefixExpansion A →ₙ* T` extending a Buss–Exel map
`ψ : A → T`. -/
noncomputable def lift {T : Type*} [Semigroup T] (ψ : A → T) (hψ : IsBussExelMap ψ) :
    PrefixExpansion A →ₙ* T where
  toFun x :=
    Quot.liftOn x.subset.val (fun l ↦ l.foldr (fun c acc ↦ (ψ c * ψ (star c)) * acc) (ψ x.val))
      (by intro _ _ hp; exact IsBussExelMap.evalList_perm hψ hp x.val)
  map_mul' x y := by
    obtain ⟨l₁, hl₁⟩ := exists_list_subset x.subset
    obtain ⟨l₂, hl₂⟩ := exists_list_subset y.subset
    let e : A := x.val * y.val * star (x.val * y.val)
    let L : List A := l₁.map (e * ·) ++ l₂.map (x.val * ·)
    have hxy_iff : ∀ u : A, (u = x.val * y.val ∨ u = e ∨ u ∈ (x * y).subset) ↔
        (u = x.val * y.val ∨ u = e ∨ u ∈ L) := fun u ↦ by
      dsimp only [L, e]; simp only [mem_mul_subset_iff, List.mem_append, List.mem_map, hl₁, hl₂]
    have h1 := hψ.quot_liftOn_eq_evalList (x * y).subset L (x.val * y.val)
      (hresp := fun _ _ hp ↦ IsBussExelMap.evalList_perm hψ hp (x.val * y.val)) hxy_iff
    have h2 := hψ.quot_liftOn_eq_evalList x.subset l₁ x.val
      (hresp := fun _ _ hp ↦ IsBussExelMap.evalList_perm hψ hp x.val)
      (fun c ↦ or_congr_right (or_congr_right (hl₁ c).symm))
    have h3 := hψ.quot_liftOn_eq_evalList y.subset l₂ y.val
      (hresp := fun _ _ hp ↦ IsBussExelMap.evalList_perm hψ hp y.val)
      (fun d ↦ or_congr_right (or_congr_right (hl₂ d).symm))
    exact h1.trans <| ((IsBussExelMap.evalList_mul_evalList_aux hψ x.val y
      (fun c hc ↦ x.mul_star_eq ((hl₁ c).mp hc)) hl₂).symm.trans
        (congrArg₂ (· * ·) h2.symm h3.symm))

/-- Evaluation of `PrefixExpansion.lift` on a generator `of a`. -/
@[simp, grind =] theorem lift_of {T : Type*} [Semigroup T] (ψ : A → T) (hψ : IsBussExelMap ψ)
    (a : A) : lift ψ hψ (of a) = ψ a :=
  hψ.quot_liftOn_eq_evalList (of a).subset [] a
    (hresp := fun _ _ hp ↦ IsBussExelMap.evalList_perm hψ hp a) fun c ↦ by
      simp only [mem_subset_of_iff, List.not_mem_nil, or_false]; tauto

/-- Evaluation of `PrefixExpansion.lift` on a generating idempotent `eps a`. -/
@[simp, grind =] theorem lift_eps {T : Type*} [Semigroup T] (ψ : A → T) (hψ : IsBussExelMap ψ)
    (a : A) : lift ψ hψ (eps a) = ψ a * ψ (star a) := by rw [eps_def, map_mul, lift_of, lift_of]

/-- Into an inverse semigroup `T`, `PrefixExpansion.lift` automatically preserves `star`. -/
theorem lift_star {T : Type*} [InverseSemigroup T] (ψ : A → T) (hψ : IsBussExelMap ψ)
    (x : PrefixExpansion A) : lift ψ hψ (star x) = star (lift ψ hψ x) :=
  InverseSemigroup.map_star (lift ψ hψ) x

/-- Extensionality for semigroup homomorphisms out of `PrefixExpansion A` via generators `of a`. -/
@[ext] theorem hom_ext {T : Type*} [Semigroup T] {φ₁ φ₂ : PrefixExpansion A →ₙ* T}
    (h : ∀ a : A, φ₁ (of a) = φ₂ (of a)) : φ₁ = φ₂ := by
  refine DFunLike.ext φ₁ φ₂ fun x ↦ ?_
  have heps : ∀ c : A, φ₁ (eps c) = φ₂ (eps c) := fun c ↦ by
    rw [eps_def, map_mul, map_mul, h c, h (star c)]
  have hlist : ∀ (l : List A) (a : A), φ₁ (listEpsMul l a) = φ₂ (listEpsMul l a) := fun l a ↦ by
    induction l with
    | nil => exact h a
    | cons c t ih => rw [listEpsMul_cons, map_mul, map_mul, heps c, ih]
  obtain ⟨l, -, -, hx⟩ := eq_listEpsMul x; rw [hx]; exact hlist l x.val

end BussExelUniversal

section UniversalEquivs

/-- Universal property of `PrefixExpansion A`: Buss–Exel maps `A → T` correspond bijectively to
semigroup homomorphisms `PrefixExpansion A →ₙ* T`. -/
noncomputable def liftEquiv (A : Type*) [InverseSemigroup A] (T : Type*) [Semigroup T] :
    {ψ : A → T // IsBussExelMap ψ} ≃ (PrefixExpansion A →ₙ* T) where
  toFun ψ := lift ψ.1 ψ.2
  invFun φ := ⟨φ ∘ of, IsBussExelMap.of_mulHom φ⟩
  left_inv ψ := Subtype.ext (funext fun a ↦ lift_of ψ.1 ψ.2 a)
  right_inv φ := hom_ext fun a ↦ lift_of (φ ∘ of) (IsBussExelMap.of_mulHom φ) a

/-- Forward evaluation of `PrefixExpansion.liftEquiv`. -/
@[simp, grind =] lemma liftEquiv_apply {A : Type*} [InverseSemigroup A] {T : Type*} [Semigroup T]
    (ψ : {ψ : A → T // IsBussExelMap ψ}) : liftEquiv A T ψ = lift ψ.1 ψ.2 := rfl

/-- Inverse evaluation of `PrefixExpansion.liftEquiv`. -/
@[simp, grind =] lemma liftEquiv_symm_apply {A : Type*} [InverseSemigroup A] {T : Type*}
    [Semigroup T] (φ : PrefixExpansion A →ₙ* T) (a : A) :
    ((liftEquiv A T).symm φ).1 a = φ (of a) := rfl

/-- Universal property of `PrefixExpansion A` for inverse semigroups: strong premorphisms `A → T`
correspond bijectively to semigroup homomorphisms `PrefixExpansion A →ₙ* T`. -/
noncomputable def strongPremorphismEquivMulHom (A : Type*) [InverseSemigroup A] (T : Type*)
    [InverseSemigroup T] :
    {ψ : A → T // IsStrongPremorphism ψ} ≃ (PrefixExpansion A →ₙ* T) :=
  (Equiv.subtypeEquivRight fun _ ↦ isBussExelMap_iff_isStrongPremorphism.symm).trans
    (liftEquiv A T)

/-- Forward evaluation of `PrefixExpansion.strongPremorphismEquivMulHom`. -/
@[simp, grind =] lemma strongPremorphismEquivMulHom_apply {A : Type*} [InverseSemigroup A]
    {T : Type*} [InverseSemigroup T] (ψ : {ψ : A → T // IsStrongPremorphism ψ}) :
    strongPremorphismEquivMulHom A T ψ =
      lift ψ.1 (isBussExelMap_iff_isStrongPremorphism.mpr ψ.2) := rfl

/-- Inverse evaluation of `PrefixExpansion.strongPremorphismEquivMulHom`. -/
@[simp, grind =] lemma strongPremorphismEquivMulHom_symm_apply {A : Type*} [InverseSemigroup A]
    {T : Type*} [InverseSemigroup T] (φ : PrefixExpansion A →ₙ* T) (a : A) :
    ((strongPremorphismEquivMulHom A T).symm φ).1 a = φ (of a) := rfl

end UniversalEquivs

/-! ### 4. Minimum Group Congruence and $E$-Unitary Equivalence -/

section MinGroupConAndEUnitary

variable {A : Type*} [InverseSemigroup A]

/-- Two elements of `PrefixExpansion A` are related by the minimum group congruence $\sigma$ iff
their `.val` components are related by $\sigma$ in `A`. -/
theorem minGroupCon_iff {x y : PrefixExpansion A} :
    minGroupCon (PrefixExpansion A) x y ↔ minGroupCon A x.val y.val := by
  rw [minGroupCon_iff_exists_naturalLE, minGroupCon_iff_exists_naturalLE]
  refine ⟨fun ⟨u, hux, huy⟩ ↦ ⟨u.val, (naturalLE_iff.mp hux).1, (naturalLE_iff.mp huy).1⟩, ?_⟩
  rintro ⟨c, hcx, hcy⟩; classical
  let f : A := c * star c
  have hf_idem : f ∈ idempotents A := mul_star_self_mem_idempotents c
  have hfx_r : f * (x.val * star x.val) = f :=
    idempotent_mul_range_of_eq hf_idem rfl (((naturalLE_tfae c x.val).out 1 3).mp hcx)
  have hfy_r : f * (y.val * star y.val) = f :=
    idempotent_mul_range_of_eq hf_idem rfl (((naturalLE_tfae c y.val).out 1 3).mp hcy)
  let u : PrefixExpansion A :=
    { subset := (x.subset ∪ y.subset).image (f * ·) ∪ {c, f}
      val := c
      val_mem := Finset.mem_union_right _ (Finset.mem_insert_self c _)
      range_mem := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self f))
      mul_star_eq := by
        intro w hw; rcases Finset.mem_union.mp hw with hxy | hcf
        · rcases Finset.mem_image.mp hxy with ⟨d, hd, rfl⟩
          have hdr : f * (d * star d) = f := by
            rcases Finset.mem_union.mp hd with hdx | hdy
            · rw [x.mul_star_eq hdx, hfx_r]
            · rw [y.mul_star_eq hdy, hfy_r]
          calc (f * d) * star (f * d) = (f * (d * star d)) * f := by
                rw [star_mul, star_eq_self_of_mem_idempotents hf_idem]; simp only [mul_assoc]
            _ = f := by rw [hdr, InverseSemigroup.mem_idempotents_iff.mp hf_idem]
        · rcases Finset.mem_insert.mp hcf with rfl | hwf
          · rfl
          · rw [Finset.mem_singleton.mp hwf, star_eq_self_of_mem_idempotents hf_idem,
              InverseSemigroup.mem_idempotents_iff.mp hf_idem] }
  refine ⟨u, naturalLE_iff.mpr ⟨hcx, fun d hd ↦ ?_⟩, naturalLE_iff.mpr ⟨hcy, fun d hd ↦ ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hd))
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hd))

/-- **Buss–Exel $E$-unitary characterization**: `PrefixExpansion A` is $E$-unitary iff `A` is
$E$-unitary. -/
theorem isEUnitary_iff :
    Semigroup.IsEUnitary (PrefixExpansion A) ↔ Semigroup.IsEUnitary A := by
  rw [Semigroup.isEUnitary_iff, Semigroup.isEUnitary_iff]
  exact ⟨fun hP _ _ he hea ↦ isIdempotentElem_iff.mp (hP (isIdempotentElem_iff.mpr he)
      (by rw [of_idempotent_mul he]; exact isIdempotentElem_iff.mpr hea)),
    fun hA _ _ he hes ↦
      isIdempotentElem_iff.mpr (hA (isIdempotentElem_iff.mp he) (isIdempotentElem_iff.mp hes))⟩

end MinGroupConAndEUnitary

section MaxGroupQuotientEquiv

/-- Canonical multiplicative isomorphism `MaxGroupQuotient (PrefixExpansion A) ≃*
MaxGroupQuotient A` identifying the maximal group quotients of $\mathcal{S}_{\mathcal{A}}$ and
$\mathcal{A}$. -/
noncomputable def maxGroupQuotientMulEquiv (A : Type*) [InverseSemigroup A] :
    MaxGroupQuotient (PrefixExpansion A) ≃* MaxGroupQuotient A where
  toFun q := (minGroupCon (PrefixExpansion A)).liftOn q (fun x ↦ mkMaxGroupQuotient x.val)
    (fun _ _ h ↦ Quotient.sound (minGroupCon_iff.mp h))
  invFun q := (minGroupCon A).liftOn q (fun a ↦ mkMaxGroupQuotient (of a))
    (fun _ _ h ↦ Quotient.sound (minGroupCon_iff.mpr h))
  left_inv q := Con.induction_on q fun x ↦
    Quotient.sound (minGroupCon_iff.mpr ((minGroupCon A).refl x.val))
  right_inv q := Con.induction_on q fun _ ↦ rfl
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul (minGroupCon A).mkMulHom x.val y.val

/-- Forward evaluation of `PrefixExpansion.maxGroupQuotientMulEquiv`. -/
@[simp, grind =] lemma maxGroupQuotientMulEquiv_mk {A : Type*} [InverseSemigroup A]
    (x : PrefixExpansion A) :
    maxGroupQuotientMulEquiv A (mkMaxGroupQuotient x) = mkMaxGroupQuotient x.val := rfl

/-- Inverse evaluation of `PrefixExpansion.maxGroupQuotientMulEquiv`. -/
@[simp, grind =] lemma maxGroupQuotientMulEquiv_symm_mk {A : Type*} [InverseSemigroup A] (a : A) :
    (maxGroupQuotientMulEquiv A).symm (mkMaxGroupQuotient a) = mkMaxGroupQuotient (of a) := rfl

end MaxGroupQuotientEquiv

end PrefixExpansion

/-! ### 5. Abstract Presentation `PrefixPresentation A` and Isomorphism with `PrefixExpansion A` -/

section AbstractPresentation

/-- Buss–Exel's three defining relations `(i)–(iii)` on `FreeSemigroup A`. -/
inductive PrefixRel (A : Type*) [InverseSemigroup A] : FreeSemigroup A → FreeSemigroup A → Prop
  /-- Relation `(i)`: $[a^*][a][b] \sim [a^*][a b]$. -/
  | left (a b : A) :
      PrefixRel A (FreeSemigroup.of (star a) * FreeSemigroup.of a * FreeSemigroup.of b)
        (FreeSemigroup.of (star a) * FreeSemigroup.of (a * b))
  /-- Relation `(ii)`: $[a][b][b^*] \sim [a b][b^*]$. -/
  | right (a b : A) :
      PrefixRel A (FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of (star b))
        (FreeSemigroup.of (a * b) * FreeSemigroup.of (star b))
  /-- Relation `(iii)`: $[a][a^*][a] \sim [a]$. -/
  | mul_star_mul_self (a : A) :
      PrefixRel A (FreeSemigroup.of a * FreeSemigroup.of (star a) * FreeSemigroup.of a)
        (FreeSemigroup.of a)

/-- The congruence on `FreeSemigroup A` generated by Buss–Exel's relations `PrefixRel A`. -/
def prefixCon (A : Type*) [InverseSemigroup A] : Con (FreeSemigroup A) := conGen (PrefixRel A)

/-- The abstract universal prefix presentation semigroup `FreeSemigroup A / prefixCon A`. -/
abbrev PrefixPresentation (A : Type*) [InverseSemigroup A] : Type _ := (prefixCon A).Quotient

namespace PrefixPresentation

variable {A : Type*} [InverseSemigroup A]

/-- Canonical generator $[a] \in \mathrm{PrefixPresentation}\,A$ associated to $a \in A$. -/
def of (a : A) : PrefixPresentation A := (prefixCon A).mkMulHom (FreeSemigroup.of a)

/-- Definitional unfolding of `PrefixPresentation.of`. -/
lemma of_def (a : A) : of a = (prefixCon A).mkMulHom (FreeSemigroup.of a) := rfl

/-- The canonical generators of `PrefixPresentation A` form a Buss–Exel map. -/
theorem isBussExelMap_of : PrefixExpansion.IsBussExelMap (of (A := A)) :=
  ⟨fun a b ↦ Quotient.sound (ConGen.Rel.of _ _ (PrefixRel.left a b)),
    fun a b ↦ Quotient.sound (ConGen.Rel.of _ _ (PrefixRel.right a b)),
    fun a ↦ Quotient.sound (ConGen.Rel.of _ _ (PrefixRel.mul_star_mul_self a))⟩

/-- Universal lift `PrefixPresentation A →ₙ* T` of any Buss–Exel map `ψ : A → T`. -/
def lift {T : Type*} [Semigroup T] (ψ : A → T) (hψ : PrefixExpansion.IsBussExelMap ψ) :
    PrefixPresentation A →ₙ* T where
  toFun q := (prefixCon A).liftOn q (FreeSemigroup.lift ψ) fun _ _ h ↦
    (Con.conGen_le (c := Con.ker (FreeSemigroup.lift ψ))).mpr (fun _ _ hab ↦ by
      cases hab with
      | left a b => simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hψ.rel_left a b]
      | right a b => simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hψ.rel_right a b]
      | mul_star_mul_self a =>
        simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hψ.mul_star_mul_self a]) h
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ map_mul (FreeSemigroup.lift ψ) _ _

/-- Evaluation of `PrefixPresentation.lift` on `PrefixPresentation.of a`. -/
@[simp, grind =] theorem lift_of {T : Type*} [Semigroup T] (ψ : A → T)
    (hψ : PrefixExpansion.IsBussExelMap ψ) (a : A) : lift ψ hψ (of a) = ψ a := rfl

/-- Extensionality for semigroup homomorphisms out of `PrefixPresentation A`. -/
@[ext] theorem hom_ext {T : Type*} [Semigroup T] {φ₁ φ₂ : PrefixPresentation A →ₙ* T}
    (h : ∀ a : A, φ₁ (of a) = φ₂ (of a)) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ fun q ↦ Con.induction_on q fun w ↦
    FreeSemigroup.recOnMul w h fun _ _ ih₁ ih₂ ↦ by rw [Con.coe_mul, map_mul, map_mul, ih₁, ih₂]

end PrefixPresentation

/-- Canonical multiplicative isomorphism `PrefixPresentation A ≃* PrefixExpansion A` identifying
the generator-and-relations presentation by `(i)–(iii)` with Buss–Exel's normal-form inverse
semigroup $\mathcal{S}_{\mathcal{A}}$. -/
noncomputable def prefixPresentationMulEquiv (A : Type*) [InverseSemigroup A] :
    PrefixPresentation A ≃* PrefixExpansion A :=
  let fwd := PrefixPresentation.lift (A := A) PrefixExpansion.of PrefixExpansion.isBussExelMap_of
  let bwd := PrefixExpansion.lift (A := A) PrefixPresentation.of PrefixPresentation.isBussExelMap_of
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul',
    left_inv := fun x ↦ DFunLike.congr_fun
      (PrefixPresentation.hom_ext (φ₁ := bwd.comp fwd) (φ₂ := MulHom.id _) fun a ↦
        PrefixExpansion.lift_of PrefixPresentation.of PrefixPresentation.isBussExelMap_of a) x,
    right_inv := fun x ↦ DFunLike.congr_fun
      (PrefixExpansion.hom_ext (φ₁ := fwd.comp bwd) (φ₂ := MulHom.id _) fun a ↦ by
        simp only [MulHom.comp_apply, MulHom.id_apply, fwd, bwd, PrefixExpansion.lift_of,
          PrefixPresentation.lift_of]) x }

/-- Forward evaluation of `prefixPresentationMulEquiv` on `PrefixPresentation.of a`. -/
@[simp, grind =] theorem prefixPresentationMulEquiv_of (A : Type*) [InverseSemigroup A] (a : A) :
    prefixPresentationMulEquiv A (PrefixPresentation.of a) = PrefixExpansion.of a := rfl

/-- Inverse evaluation of `prefixPresentationMulEquiv` on `PrefixExpansion.of a`. -/
@[simp, grind =] theorem prefixPresentationMulEquiv_symm_of (A : Type*) [InverseSemigroup A]
    (a : A) : (prefixPresentationMulEquiv A).symm (PrefixExpansion.of a) =
      PrefixPresentation.of a :=
  PrefixExpansion.lift_of PrefixPresentation.of PrefixPresentation.isBussExelMap_of a

end AbstractPresentation

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness: `PrefixExpansion Semigroup.BicyclicMonoid` is $E$-unitary. -/
theorem isEUnitary_prefixExpansion_bicyclicMonoid :
    Semigroup.IsEUnitary (PrefixExpansion Semigroup.BicyclicMonoid) :=
  PrefixExpansion.isEUnitary_iff.mpr Semigroup.BicyclicMonoid.isEUnitary

/-- In `PrefixExpansion Semigroup.BicyclicMonoid`, `of (1, 0) * of (0, 1) ≠ of 1`. -/
theorem of_q_mul_of_p_ne_of_one :
    PrefixExpansion.of (Semigroup.BicyclicMonoid.mk 1 0) *
        PrefixExpansion.of (Semigroup.BicyclicMonoid.mk 0 1) ≠
      PrefixExpansion.of (1 : Semigroup.BicyclicMonoid) := by
  intro h
  have hval := congrArg PrefixExpansion.val h
  simp only [PrefixExpansion.mul_val, PrefixExpansion.val_of, ← Semigroup.BicyclicMonoid.q_def,
    ← Semigroup.BicyclicMonoid.p_def] at hval
  exact Semigroup.BicyclicMonoid.q_mul_p_ne_one hval

/-- Even though `(0, 1) * (1, 0) = 1` in `Semigroup.BicyclicMonoid`, in
`PrefixExpansion Semigroup.BicyclicMonoid` one has `of (0, 1) * of (1, 0) ≠ of 1`, showing that
`PrefixExpansion` is strictly larger than `BicyclicMonoid` (`proj` is not injective). -/
theorem of_p_mul_of_q_ne_of_one :
    PrefixExpansion.of (Semigroup.BicyclicMonoid.mk 0 1) *
        PrefixExpansion.of (Semigroup.BicyclicMonoid.mk 1 0) ≠
      PrefixExpansion.of (1 : Semigroup.BicyclicMonoid) := by
  intro h
  rw [← Semigroup.BicyclicMonoid.p_def, ← Semigroup.BicyclicMonoid.q_def] at h
  have hp_mem : Semigroup.BicyclicMonoid.p ∈
      (PrefixExpansion.of Semigroup.BicyclicMonoid.p *
        PrefixExpansion.of Semigroup.BicyclicMonoid.q).subset := by
    rw [PrefixExpansion.mem_mul_subset_iff, PrefixExpansion.val_of, PrefixExpansion.val_of]
    refine Or.inl ⟨Semigroup.BicyclicMonoid.p, PrefixExpansion.mem_subset_of_iff.mpr (Or.inl rfl),
      ?_⟩
    rw [Semigroup.BicyclicMonoid.p_mul_q, Semigroup.BicyclicMonoid.mul_star_self,
      Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.idem_zero, one_mul]
  rw [h, PrefixExpansion.mem_subset_of_iff, Semigroup.BicyclicMonoid.mul_star_self,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.idem_zero, or_self] at hp_mem
  have hp_right := congrArg Semigroup.BicyclicMonoid.right hp_mem
  simp only [Semigroup.BicyclicMonoid.p_right, Semigroup.BicyclicMonoid.one_right] at hp_right
  omega

/-- The projection `PrefixExpansion.proj : PrefixExpansion Semigroup.BicyclicMonoid →ₙ*
Semigroup.BicyclicMonoid` is not injective. -/
theorem not_injective_proj_bicyclicMonoid :
    ¬ Function.Injective (PrefixExpansion.proj (A := Semigroup.BicyclicMonoid)) := fun hinj ↦
  of_p_mul_of_q_ne_of_one <| hinj <| by
    simp only [map_mul, PrefixExpansion.proj_apply, PrefixExpansion.val_of,
      ← Semigroup.BicyclicMonoid.p_def, ← Semigroup.BicyclicMonoid.q_def]
    exact Semigroup.BicyclicMonoid.p_mul_q

/-- Negative `[Nontrivial]` witness: `PrefixExpansion (BrandtSemigroup (Multiplicative ℤ) (Fin 2))`
is not $E$-unitary. -/
theorem not_isEUnitary_prefixExpansion_brandt_int_fin2 :
    ¬ Semigroup.IsEUnitary
        (PrefixExpansion (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2))) := by
  rw [PrefixExpansion.isEUnitary_iff]; exact Semigroup.BrandtSemigroup.not_isEUnitary

end NontrivialWitnesses

end InverseSemigroup
