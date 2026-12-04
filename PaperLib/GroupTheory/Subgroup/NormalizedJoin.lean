module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.Subgroup.NormalizedJoin

/-!
# Equivariant Gluing, Pullback Injectivity, and Normalizer Isomorphisms on Subgroup Joins

Given subgroups `H, K ≤ G` with `K ≤ Subgroup.normalizer (H : Set G)` (or `H ≤ normalizer K`), the
pointwise product `H * K` equals `H ⊔ K`. Using `TauCeti`'s `Subgroup.liftSupOfRightLeNormalizer`
and `Subgroup.mem_sup_of_right_le_normalizer_left`, this module develops right- and left-compatible
homomorphism pairs, universal Hom-set bijections (and commutative-target group isomorphisms),
functoriality, image decomposition, Dedekind modular restriction, kernel and pullback injectivity
criteria, the right-normalizer diamond isomorphism `K ⧸ (H ⊓ K) ≃* (H ⊔ K) ⧸ H` with unconditional
index identities, and concrete examples on `DihedralGroup 4` and `(ZMod 2)²`.

## Main declarations

- `Subgroup.IsRightCompatiblePair`, `Subgroup.IsLeftCompatiblePair`: conjugation-equivariant pairs
  `(f : H →* D, g : K →* D)` agreeing on `H ⊓ K` under `K ≤ normalizer H` or `H ≤ normalizer K`.
- `Subgroup.IsRightCompatiblePair.liftSup`, `Subgroup.liftSupRightEquiv`,
  `Subgroup.liftSupRightMulEquiv`, `Subgroup.IsLeftCompatiblePair.liftSup`,
  `Subgroup.liftSupLeftEquiv`: glued homomorphisms on `↥(H ⊔ K)` and universal Hom-set bijections.
- `Subgroup.IsRightCompatiblePair.comp_liftSup`, `Subgroup.IsRightCompatiblePair.range_liftSup`,
  `Subgroup.sup_inf_eq_of_right_le_normalizer`, `Subgroup.IsRightCompatiblePair.liftSupMulEquiv`:
  functoriality, range decomposition, modular restriction, and join isomorphism `↥(H ⊔ K) ≃* D`.
- `QuotientGroup.quotientInfRightNormalizerMulEquiv`,
  `Subgroup.index_subgroupOf_sup_of_right_le_normalizer`,
  `Subgroup.relIndex_sup_of_right_le_normalizer`: right-normalizer diamond isomorphism and indices.
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

section CompatibleDefs

variable {G D : Type*} [Group G] [Group D]

/-- Given `K ≤ normalizer (H : Set G)`, homomorphisms `f : H →* D` and `g : K →* D` form a
right-compatible pair if `f` is conjugation-equivariant via `g` and agrees with `g` on `H ⊓ K`. -/
def IsRightCompatiblePair (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G))
    (f : H →* D) (g : K →* D) : Prop :=
  (∀ (b : K) (a : H), f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
    g b * f a * (g b)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩

/-- Explicit unfolding formula for `Subgroup.IsRightCompatiblePair`. -/
theorem isRightCompatiblePair_def (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G))
    (f : H →* D) (g : K →* D) : IsRightCompatiblePair H K hLE f g =
      ((∀ (b : K) (a : H), f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
        g b * f a * (g b)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩) := rfl

/-- `Subgroup.IsRightCompatiblePair` holds iff `f` is conjugation-equivariant via `g` and agrees
with `g` on `H ⊓ K`. -/
theorem isRightCompatiblePair_iff (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G))
    (f : H →* D) (g : K →* D) : IsRightCompatiblePair H K hLE f g ↔
      (∀ (b : K) (a : H), f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
        g b * f a * (g b)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ := Iff.rfl

/-- Given `H ≤ normalizer (K : Set G)`, homomorphisms `f : H →* D` and `g : K →* D` form a
left-compatible pair if `g` is conjugation-equivariant via `f` and agrees with `f` on `H ⊓ K`. -/
def IsLeftCompatiblePair (H K : Subgroup G) (hLE : H ≤ normalizer (K : Set G))
    (f : H →* D) (g : K →* D) : Prop :=
  (∀ (a : H) (b : K), g ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩ =
    f a * g b * (f a)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩

/-- Explicit unfolding formula for `Subgroup.IsLeftCompatiblePair`. -/
theorem isLeftCompatiblePair_def (H K : Subgroup G) (hLE : H ≤ normalizer (K : Set G))
    (f : H →* D) (g : K →* D) : IsLeftCompatiblePair H K hLE f g =
      ((∀ (a : H) (b : K), g ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩ =
        f a * g b * (f a)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩) := rfl

/-- `Subgroup.IsLeftCompatiblePair` holds iff `g` is conjugation-equivariant via `f` and agrees
with `f` on `H ⊓ K`. -/
theorem isLeftCompatiblePair_iff (H K : Subgroup G) (hLE : H ≤ normalizer (K : Set G))
    (f : H →* D) (g : K →* D) : IsLeftCompatiblePair H K hLE f g ↔
      (∀ (a : H) (b : K), g ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩ =
        f a * g b * (f a)⁻¹) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ := Iff.rfl

/-- The trivial homomorphisms `(1, 1)` form a right-compatible pair into any group `D`. -/
theorem IsRightCompatiblePair.one (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G)) :
    IsRightCompatiblePair H K hLE (1 : H →* D) (1 : K →* D) := by
  simp [isRightCompatiblePair_iff]

/-- Restricting `F : ↥(H ⊔ K) →* D` to `H` and `K` yields a right-compatible pair when
`K ≤ normalizer (H : Set G)`. -/
theorem isRightCompatiblePair_comp_inclusion (H K : Subgroup G)
    (hLE : K ≤ normalizer (H : Set G)) (F : ↥(H ⊔ K) →* D) :
    IsRightCompatiblePair H K hLE (F.comp (inclusion le_sup_left))
      (F.comp (inclusion le_sup_right)) := by
  refine ⟨fun b a ↦ ?_, fun _ ↦ congrArg F rfl⟩
  have hconj : inclusion le_sup_left
      ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
    inclusion le_sup_right b * inclusion le_sup_left a * (inclusion le_sup_right b)⁻¹ :=
    Subtype.ext rfl
  simp [MonoidHom.comp_apply, hconj]

/-- Restricting `F : ↥(H ⊔ K) →* D` to `H` and `K` yields a left-compatible pair when
`H ≤ normalizer (K : Set G)`. -/
theorem isLeftCompatiblePair_comp_inclusion (H K : Subgroup G)
    (hLE : H ≤ normalizer (K : Set G)) (F : ↥(H ⊔ K) →* D) :
    IsLeftCompatiblePair H K hLE (F.comp (inclusion le_sup_left))
      (F.comp (inclusion le_sup_right)) := by
  refine ⟨fun a b ↦ ?_, fun _ ↦ congrArg F rfl⟩
  have hconj : inclusion le_sup_right
      ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩ =
    inclusion le_sup_left a * inclusion le_sup_right b * (inclusion le_sup_left a)⁻¹ :=
    Subtype.ext rfl
  simp [MonoidHom.comp_apply, hconj]

end CompatibleDefs

section RightCompatibleAPI

variable {G D : Type*} [Group G] [Group D] {H K : Subgroup G} {hLE : K ≤ normalizer (H : Set G)}
  {f : H →* D} {g : K →* D}

/-- Elementwise conjugation equivariance of a right-compatible pair `(f, g)`. -/
theorem IsRightCompatiblePair.conj_eq (hfg : IsRightCompatiblePair H K hLE f g) (b : K) (a : H) :
    f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
      g b * f a * (g b)⁻¹ := hfg.1 b a

/-- Agreement on `H ⊓ K` of a right-compatible pair `(f, g)`. -/
theorem IsRightCompatiblePair.agree (hfg : IsRightCompatiblePair H K hLE f g) (x : ↥(H ⊓ K)) :
    f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ := hfg.2 x

/-- Rewriting conjugation equivariance in bundled `H.normalizerMonoidHom` form. -/
theorem IsRightCompatiblePair.semidirectConj (hfg : IsRightCompatiblePair H K hLE f g) (b : K) :
    f.comp (((H.normalizerMonoidHom).comp (inclusion hLE)) b).toMonoidHom =
      (MulAut.conj (g b)).toMonoidHom.comp f := by ext a; exact hfg.conj_eq b a

variable (H K hLE f g) in
/-- Equivalence between `Subgroup.IsRightCompatiblePair` and the bundled `normalizerMonoidHom`
conjugation hypothesis of `Subgroup.liftSupOfRightLeNormalizer`. -/
theorem isRightCompatiblePair_iff_semidirectConj : IsRightCompatiblePair H K hLE f g ↔
      (∀ b : K, f.comp (((H.normalizerMonoidHom).comp (inclusion hLE)) b).toMonoidHom =
        (MulAut.conj (g b)).toMonoidHom.comp f) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ :=
  ⟨fun hfg ↦ ⟨hfg.semidirectConj, hfg.agree⟩,
    fun ⟨hconj, hagree⟩ ↦ ⟨fun b a ↦ DFunLike.congr_fun (hconj b) a, hagree⟩⟩

variable (hLE) in
/-- When `Disjoint H K`, conjugation equivariance alone gives right-compatibility. -/
theorem IsRightCompatiblePair.of_disjoint (hdisj : Disjoint H K)
    (hconj : ∀ (b : K) (a : H),
      f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
        g b * f a * (g b)⁻¹) : IsRightCompatiblePair H K hLE f g := by
  refine ⟨hconj, fun x ↦ ?_⟩
  have hx1 : (x : G) = 1 := mem_bot.mp ((disjoint_iff.mp hdisj) ▸ x.2)
  rw [show (⟨x, x.2.1⟩ : H) = 1 from Subtype.ext hx1,
    show (⟨x, x.2.2⟩ : K) = 1 from Subtype.ext hx1, map_one, map_one]

variable (hLE f g) in
/-- Under `Disjoint H K`, right-compatibility reduces to conjugation equivariance. -/
theorem isRightCompatiblePair_iff_of_disjoint (hdisj : Disjoint H K) :
    IsRightCompatiblePair H K hLE f g ↔
      ∀ (b : K) (a : H), f ⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ =
        g b * f a * (g b)⁻¹ :=
  ⟨fun hfg ↦ hfg.conj_eq, IsRightCompatiblePair.of_disjoint hLE hdisj⟩

variable (f g) in
/-- Under `K ≤ centralizer (H : Set G)`, right-compatibility reduces to commuting images
`Commute (f a) (g b)` together with agreement on `H ⊓ K`. -/
theorem isRightCompatiblePair_iff_of_le_centralizer (hcent : K ≤ centralizer (H : Set G)) :
    IsRightCompatiblePair H K hLE f g ↔
      (∀ (a : H) (b : K), Commute (f a) (g b)) ∧ ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ := by
  rw [isRightCompatiblePair_iff]
  refine and_congr ⟨fun hconj a b ↦ ?_, fun hcomm b a ↦ ?_⟩ Iff.rfl
  · have hab : (a : G) * b = (b : G) * a := mem_centralizer_iff.mp (hcent b.2) a a.2
    have htriv : (⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ : H) = a :=
      Subtype.ext (by simp [← hab])
    have heq := hconj b a; rw [htriv, eq_mul_inv_iff_mul_eq] at heq; exact heq
  · have hab : (a : G) * b = (b : G) * a := mem_centralizer_iff.mp (hcent b.2) a a.2
    have htriv : (⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩ : H) = a :=
      Subtype.ext (by simp [← hab])
    rw [htriv, eq_mul_inv_iff_mul_eq]; exact hcomm a b

/-- Constructor for `Subgroup.IsRightCompatiblePair` from `K ≤ centralizer (H : Set G)`, commuting
images, and agreement on `H ⊓ K`. -/
theorem IsRightCompatiblePair.of_le_centralizer (hcent : K ≤ centralizer (H : Set G))
    (hcomm : ∀ (a : H) (b : K), Commute (f a) (g b))
    (hagree : ∀ x : ↥(H ⊓ K), f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩) :
    IsRightCompatiblePair H K (hcent.trans (centralizer_le_normalizer (H : Set G))) f g :=
  (isRightCompatiblePair_iff_of_le_centralizer f g hcent).mpr ⟨hcomm, hagree⟩

/-- Glue a right-compatible pair `(f, g)` across `↥(H ⊔ K)` via
`Subgroup.liftSupOfRightLeNormalizer`. -/
noncomputable def IsRightCompatiblePair.liftSup (hfg : IsRightCompatiblePair H K hLE f g) :
    ↥(H ⊔ K) →* D := liftSupOfRightLeNormalizer H K hLE f g hfg.semidirectConj hfg.agree

/-- Explicit unfolding formula for `Subgroup.IsRightCompatiblePair.liftSup`. -/
theorem IsRightCompatiblePair.liftSup_def (hfg : IsRightCompatiblePair H K hLE f g) :
    hfg.liftSup = liftSupOfRightLeNormalizer H K hLE f g hfg.semidirectConj hfg.agree := rfl

/-- Evaluating `hfg.liftSup` on a product `a * b` (`a : H`, `b : K`) yields `f a * g b`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSup_mul (hfg : IsRightCompatiblePair H K hLE f g)
    (a : H) (b : K) : hfg.liftSup ⟨(a : G) * b, mul_mem_sup a.2 b.2⟩ = f a * g b :=
  liftSupOfRightLeNormalizer_mul H K hLE f g hfg.semidirectConj hfg.agree a b

/-- Restricting `hfg.liftSup` to `a : H` via `inclusion le_sup_left` recovers `f a`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSup_left
    (hfg : IsRightCompatiblePair H K hLE f g) (a : H) :
    hfg.liftSup (inclusion le_sup_left a) = f a :=
  liftSupOfRightLeNormalizer_left H K hLE f g hfg.semidirectConj hfg.agree a

/-- Restricting `hfg.liftSup` to `b : K` via `inclusion le_sup_right` recovers `g b`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSup_right
    (hfg : IsRightCompatiblePair H K hLE f g) (b : K) :
    hfg.liftSup (inclusion le_sup_right b) = g b :=
  liftSupOfRightLeNormalizer_right H K hLE f g hfg.semidirectConj hfg.agree b

/-- Composing `hfg.liftSup` with `inclusion le_sup_left` recovers `f`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSup_comp_left
    (hfg : IsRightCompatiblePair H K hLE f g) : hfg.liftSup.comp (inclusion le_sup_left) = f :=
  liftSupOfRightLeNormalizer_comp_left H K hLE f g hfg.semidirectConj hfg.agree

/-- Composing `hfg.liftSup` with `inclusion le_sup_right` recovers `g`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSup_comp_right
    (hfg : IsRightCompatiblePair H K hLE f g) : hfg.liftSup.comp (inclusion le_sup_right) = g :=
  liftSupOfRightLeNormalizer_comp_right H K hLE f g hfg.semidirectConj hfg.agree

/-- Uniqueness of `hfg.liftSup` determined by its restrictions to `H` and `K`. -/
theorem IsRightCompatiblePair.eq_liftSup (hfg : IsRightCompatiblePair H K hLE f g)
    (F : ↥(H ⊔ K) →* D) (hF : F.comp (inclusion le_sup_left) = f)
    (hG : F.comp (inclusion le_sup_right) = g) : F = hfg.liftSup :=
  eq_liftSupOfRightLeNormalizer H K hLE f g hfg.semidirectConj hfg.agree F hF hG

end RightCompatibleAPI

section LeftCompatibleAPI

variable {G D : Type*} [Group G] [Group D] {H K : Subgroup G} {hLE : H ≤ normalizer (K : Set G)}
  {f : H →* D} {g : K →* D}

/-- Elementwise conjugation equivariance of a left-compatible pair `(f, g)`. -/
theorem IsLeftCompatiblePair.conj_eq (hfg : IsLeftCompatiblePair H K hLE f g) (a : H) (b : K) :
    g ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩ =
      f a * g b * (f a)⁻¹ := hfg.1 a b

/-- Agreement on `H ⊓ K` of a left-compatible pair `(f, g)`. -/
theorem IsLeftCompatiblePair.agree (hfg : IsLeftCompatiblePair H K hLE f g) (x : ↥(H ⊓ K)) :
    f ⟨x, x.2.1⟩ = g ⟨x, x.2.2⟩ := hfg.2 x

/-- Swapping factors sends a left-compatible pair for `(H, K)` to a right-compatible pair for
`(K, H)`. -/
theorem IsLeftCompatiblePair.toRightCompatiblePair_swap (hfg : IsLeftCompatiblePair H K hLE f g) :
    IsRightCompatiblePair K H hLE g f :=
  ⟨hfg.conj_eq, fun x ↦ (hfg.agree ⟨x, x.2.2, x.2.1⟩).symm⟩

/-- Swapping factors sends a right-compatible pair for `(K, H)` to a left-compatible pair for
`(H, K)`. -/
theorem IsRightCompatiblePair.toLeftCompatiblePair_swap (hgf : IsRightCompatiblePair K H hLE g f) :
    IsLeftCompatiblePair H K hLE f g :=
  ⟨hgf.conj_eq, fun x ↦ (hgf.agree ⟨x, x.2.2, x.2.1⟩).symm⟩

variable (H K hLE f g) in
/-- `(f, g)` is left-compatible for `(H, K)` if and only if `(g, f)` is right-compatible for
`(K, H)`. -/
theorem isLeftCompatiblePair_iff_isRightCompatiblePair_swap :
    IsLeftCompatiblePair H K hLE f g ↔ IsRightCompatiblePair K H hLE g f :=
  ⟨IsLeftCompatiblePair.toRightCompatiblePair_swap,
    IsRightCompatiblePair.toLeftCompatiblePair_swap⟩

/-- Every element of `H ⊔ K` is a product `a * b` with `a ∈ H` and `b ∈ K` when `H` normalizes
`K`. -/
@[to_additive /-- Every element of `H ⊔ K` is a sum `a + b` with `a ∈ H` and `b ∈ K` when `H`
normalizes `K`. -/]
theorem mem_sup_of_left_le_normalizer_right (hLE : H ≤ normalizer (K : Set G)) {g : G} :
    g ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, a * b = g := by
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right H K hLE, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- Glue a left-compatible pair `(f, g)` across `↥(H ⊔ K)` when `H` normalizes `K`, sending
`⟨(a : G) * b, _⟩` to `f a * g b`. -/
noncomputable def IsLeftCompatiblePair.liftSup (hfg : IsLeftCompatiblePair H K hLE f g) :
    ↥(H ⊔ K) →* D :=
  hfg.toRightCompatiblePair_swap.liftSup.comp
    (MulEquiv.subgroupCongr (sup_comm (a := H) (b := K))).toMonoidHom

/-- Explicit unfolding formula for `Subgroup.IsLeftCompatiblePair.liftSup`. -/
theorem IsLeftCompatiblePair.liftSup_def (hfg : IsLeftCompatiblePair H K hLE f g) :
    hfg.liftSup = hfg.toRightCompatiblePair_swap.liftSup.comp
      (MulEquiv.subgroupCongr (sup_comm (a := H) (b := K))).toMonoidHom := rfl

/-- Evaluating `hfg.liftSup` on a product `a * b` (`a : H`, `b : K`) yields `f a * g b`. -/
@[simp, grind =]
theorem IsLeftCompatiblePair.liftSup_mul (hfg : IsLeftCompatiblePair H K hLE f g)
    (a : H) (b : K) : hfg.liftSup ⟨(a : G) * b, mul_mem_sup a.2 b.2⟩ = f a * g b := by
  let b' : K := ⟨(a : G) * b * (a : G)⁻¹, (mem_normalizer_iff.mp (hLE a.2) b).mp b.2⟩
  have hswap : MulEquiv.subgroupCongr (sup_comm (a := H) (b := K))
      ⟨(a : G) * b, mul_mem_sup a.2 b.2⟩ = ⟨(b' : G) * a, mul_mem_sup b'.2 a.2⟩ :=
    Subtype.ext (by simp [b', inv_mul_cancel_right])
  rw [IsLeftCompatiblePair.liftSup_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hswap,
    IsRightCompatiblePair.liftSup_mul, hfg.conj_eq a b, inv_mul_cancel_right]

/-- Restricting `hfg.liftSup` to `a : H` via `inclusion le_sup_left` recovers `f a`. -/
@[simp, grind =]
theorem IsLeftCompatiblePair.liftSup_left
    (hfg : IsLeftCompatiblePair H K hLE f g) (a : H) :
    hfg.liftSup (inclusion le_sup_left a) = f a := by
  rw [show inclusion (le_sup_left : H ≤ H ⊔ K) a = ⟨(a : G) * (1 : K), mul_mem_sup a.2 K.one_mem⟩
    from Subtype.ext (by simp), hfg.liftSup_mul, map_one, mul_one]

/-- Restricting `hfg.liftSup` to `b : K` via `inclusion le_sup_right` recovers `g b`. -/
@[simp, grind =]
theorem IsLeftCompatiblePair.liftSup_right
    (hfg : IsLeftCompatiblePair H K hLE f g) (b : K) :
    hfg.liftSup (inclusion le_sup_right b) = g b := by
  rw [show inclusion (le_sup_right : K ≤ H ⊔ K) b = ⟨(1 : H) * (b : G), mul_mem_sup H.one_mem b.2⟩
    from Subtype.ext (by simp), hfg.liftSup_mul, map_one, one_mul]

/-- Composing `hfg.liftSup` with `inclusion le_sup_left` recovers `f`. -/
@[simp, grind =]
theorem IsLeftCompatiblePair.liftSup_comp_left
    (hfg : IsLeftCompatiblePair H K hLE f g) : hfg.liftSup.comp (inclusion le_sup_left) = f := by
  ext a; exact hfg.liftSup_left a

/-- Composing `hfg.liftSup` with `inclusion le_sup_right` recovers `g`. -/
@[simp, grind =]
theorem IsLeftCompatiblePair.liftSup_comp_right
    (hfg : IsLeftCompatiblePair H K hLE f g) : hfg.liftSup.comp (inclusion le_sup_right) = g := by
  ext b; exact hfg.liftSup_right b

/-- Uniqueness of the left-glued homomorphism `hfg.liftSup` from its restrictions to `H` and `K`. -/
theorem IsLeftCompatiblePair.eq_liftSup (hfg : IsLeftCompatiblePair H K hLE f g)
    (F : ↥(H ⊔ K) →* D) (hF : F.comp (inclusion le_sup_left) = f)
    (hG : F.comp (inclusion le_sup_right) = g) : F = hfg.liftSup := by
  ext x; obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_of_left_le_normalizer_right hLE).mp x.2
  rw [show x = inclusion le_sup_left ⟨a, ha⟩ * inclusion le_sup_right ⟨b, hb⟩ from
    Subtype.ext hab.symm, map_mul, map_mul, hfg.liftSup_left, hfg.liftSup_right]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hF ⟨a, ha⟩) (DFunLike.congr_fun hG ⟨b, hb⟩)

end LeftCompatibleAPI

section HomSetEquivs

variable {G D : Type*} [Group G] [Group D] (H K : Subgroup G)

/-- Universal Hom-set bijection for right-normalized joins: restriction to `H` and `K` identifies
`↥(H ⊔ K) →* D` with right-compatible pairs in `(H →* D) × (K →* D)`. -/
noncomputable def liftSupRightEquiv (hLE : K ≤ normalizer (H : Set G)) :
    (↥(H ⊔ K) →* D) ≃ {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2} where
  toFun F := ⟨(F.comp (inclusion le_sup_left), F.comp (inclusion le_sup_right)),
    isRightCompatiblePair_comp_inclusion H K hLE F⟩
  invFun p := p.2.liftSup
  left_inv F := (IsRightCompatiblePair.eq_liftSup _ F rfl rfl).symm
  right_inv p := by ext x; exacts [p.2.liftSup_left x, p.2.liftSup_right x]

/-- `Subgroup.liftSupRightEquiv` sends `F : ↥(H ⊔ K) →* D` to its restrictions to `H` and `K`. -/
@[simp, grind =]
theorem liftSupRightEquiv_apply (hLE : K ≤ normalizer (H : Set G)) (F : ↥(H ⊔ K) →* D) :
    (liftSupRightEquiv H K hLE F :
      {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2}) =
      ⟨(F.comp (inclusion le_sup_left), F.comp (inclusion le_sup_right)),
        isRightCompatiblePair_comp_inclusion H K hLE F⟩ := rfl

/-- The inverse of `Subgroup.liftSupRightEquiv` sends a right-compatible pair `p` to
`p.2.liftSup`. -/
@[simp, grind =]
theorem liftSupRightEquiv_symm_apply (hLE : K ≤ normalizer (H : Set G))
    (p : {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2}) :
    (liftSupRightEquiv H K hLE).symm p = p.2.liftSup := rfl

/-- Universal Hom-set bijection for left-normalized joins: restriction to `H` and `K` identifies
`↥(H ⊔ K) →* D` with left-compatible pairs in `(H →* D) × (K →* D)`. -/
noncomputable def liftSupLeftEquiv (hLE : H ≤ normalizer (K : Set G)) :
    (↥(H ⊔ K) →* D) ≃ {p : (H →* D) × (K →* D) // IsLeftCompatiblePair H K hLE p.1 p.2} where
  toFun F := ⟨(F.comp (inclusion le_sup_left), F.comp (inclusion le_sup_right)),
    isLeftCompatiblePair_comp_inclusion H K hLE F⟩
  invFun p := p.2.liftSup
  left_inv F := (IsLeftCompatiblePair.eq_liftSup _ F rfl rfl).symm
  right_inv p := by ext x; exacts [p.2.liftSup_left x, p.2.liftSup_right x]

/-- `Subgroup.liftSupLeftEquiv` sends `F : ↥(H ⊔ K) →* D` to its restrictions to `H` and `K`. -/
@[simp, grind =]
theorem liftSupLeftEquiv_apply (hLE : H ≤ normalizer (K : Set G)) (F : ↥(H ⊔ K) →* D) :
    (liftSupLeftEquiv H K hLE F :
      {p : (H →* D) × (K →* D) // IsLeftCompatiblePair H K hLE p.1 p.2}) =
      ⟨(F.comp (inclusion le_sup_left), F.comp (inclusion le_sup_right)),
        isLeftCompatiblePair_comp_inclusion H K hLE F⟩ := rfl

/-- The inverse of `Subgroup.liftSupLeftEquiv` sends a left-compatible pair `p` to
`p.2.liftSup`. -/
@[simp, grind =]
theorem liftSupLeftEquiv_symm_apply (hLE : H ≤ normalizer (K : Set G))
    (p : {p : (H →* D) × (K →* D) // IsLeftCompatiblePair H K hLE p.1 p.2}) :
    (liftSupLeftEquiv H K hLE).symm p = p.2.liftSup := rfl

end HomSetEquivs

section LiftSupRightMulEquiv

variable {G D : Type*} [Group G] [CommGroup D]

/-- Over a commutative target group `D`, right-compatible pairs are closed under multiplication. -/
theorem IsRightCompatiblePair.mul {H K : Subgroup G} {hLE : K ≤ normalizer (H : Set G)}
    {f₁ f₂ : H →* D} {g₁ g₂ : K →* D}
    (h₁ : IsRightCompatiblePair H K hLE f₁ g₁) (h₂ : IsRightCompatiblePair H K hLE f₂ g₂) :
    IsRightCompatiblePair H K hLE (f₁ * f₂) (g₁ * g₂) := by
  refine ⟨fun b a ↦ ?_, fun x ↦ by simp [MonoidHom.mul_apply, h₁.agree x, h₂.agree x]⟩
  rw [MonoidHom.mul_apply, (h₁.conj_eq b a).trans (mul_inv_cancel_comm _ _),
    (h₂.conj_eq b a).trans (mul_inv_cancel_comm _ _)]
  exact (mul_inv_cancel_comm ((g₁ * g₂) b) ((f₁ * f₂) a)).symm

/-- Over a commutative target group `D`, right-compatible pairs are closed under inversion. -/
theorem IsRightCompatiblePair.inv {H K : Subgroup G} {hLE : K ≤ normalizer (H : Set G)}
    {f : H →* D} {g : K →* D} (h : IsRightCompatiblePair H K hLE f g) :
    IsRightCompatiblePair H K hLE f⁻¹ g⁻¹ := by
  refine ⟨fun b a ↦ ?_, fun x ↦ by simp [MonoidHom.inv_apply, h.agree x]⟩
  rw [MonoidHom.inv_apply, (h.conj_eq b a).trans (mul_inv_cancel_comm _ _)]
  exact (mul_inv_cancel_comm (g⁻¹ b) (f⁻¹ a)).symm

/-- Coordinatewise `CommGroup` structure on right-compatible pairs into a commutative group `D`. -/
instance instCommGroupSubtypeIsRightCompatiblePair (H K : Subgroup G)
    (hLE : K ≤ normalizer (H : Set G)) :
    CommGroup {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2} where
  mul p q := ⟨p.1 * q.1, p.2.mul q.2⟩; one := ⟨1, IsRightCompatiblePair.one H K hLE⟩
  inv p := ⟨p.1⁻¹, p.2.inv⟩; mul_assoc p q r := Subtype.ext (mul_assoc p.1 q.1 r.1)
  one_mul p := Subtype.ext (one_mul p.1); mul_one p := Subtype.ext (mul_one p.1)
  inv_mul_cancel p := Subtype.ext (inv_mul_cancel p.1)
  mul_comm p q := Subtype.ext (mul_comm p.1 q.1)

/-- When `D` is commutative, `Subgroup.liftSupRightEquiv` upgrades to a group isomorphism under
pointwise multiplication of homomorphisms. -/
noncomputable def liftSupRightMulEquiv (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G)) :
    (↥(H ⊔ K) →* D) ≃* {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2} where
  toEquiv := liftSupRightEquiv H K hLE
  map_mul' _ _ := by ext x <;> rfl

/-- Underlying `Equiv` of `Subgroup.liftSupRightMulEquiv`. -/
theorem liftSupRightMulEquiv_toEquiv (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G)) :
    (liftSupRightMulEquiv H K hLE : (↥(H ⊔ K) →* D) ≃* _).toEquiv = liftSupRightEquiv H K hLE := rfl

/-- `Subgroup.liftSupRightMulEquiv` sends `F : ↥(H ⊔ K) →* D` to its restrictions to `H` and
`K`. -/
@[simp, grind =]
theorem liftSupRightMulEquiv_apply (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G))
    (F : ↥(H ⊔ K) →* D) : (liftSupRightMulEquiv H K hLE F :
      {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2}) =
      ⟨(F.comp (inclusion le_sup_left), F.comp (inclusion le_sup_right)),
        isRightCompatiblePair_comp_inclusion H K hLE F⟩ := rfl

/-- The inverse of `Subgroup.liftSupRightMulEquiv` sends a right-compatible pair `p` to
`p.2.liftSup`. -/
@[simp, grind =]
theorem liftSupRightMulEquiv_symm_apply (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G))
    (p : {p : (H →* D) × (K →* D) // IsRightCompatiblePair H K hLE p.1 p.2}) :
    (liftSupRightMulEquiv H K hLE).symm p = p.2.liftSup := rfl

end LiftSupRightMulEquiv

section FunctorialityAndModularity

variable {G D D' : Type*} [Group G] [Group D] [Group D'] {H K : Subgroup G}
  {hLE : K ≤ normalizer (H : Set G)} {f : H →* D} {g : K →* D}

/-- Post-composing a right-compatible pair `(f, g)` with `ψ : D →* D'` preserves compatibility. -/
theorem IsRightCompatiblePair.comp (hfg : IsRightCompatiblePair H K hLE f g) (ψ : D →* D') :
    IsRightCompatiblePair H K hLE (ψ.comp f) (ψ.comp g) :=
  ⟨fun b a ↦ by simpa [MonoidHom.comp_apply] using congrArg ψ (hfg.conj_eq b a),
    fun x ↦ congrArg ψ (hfg.agree x)⟩

/-- Post-composing `hfg.liftSup` with `ψ : D →* D'` coincides with gluing `(ψ.comp f, ψ.comp g)`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.comp_liftSup (hfg : IsRightCompatiblePair H K hLE f g)
    (ψ : D →* D') : ψ.comp hfg.liftSup = (hfg.comp ψ).liftSup :=
  (hfg.comp ψ).eq_liftSup (ψ.comp hfg.liftSup)
    (by rw [MonoidHom.comp_assoc, hfg.liftSup_comp_left])
    (by rw [MonoidHom.comp_assoc, hfg.liftSup_comp_right])

/-- For `K ≤ normalizer (H : Set G)`, `(H.subtype, K.subtype)` is right-compatible. -/
theorem isRightCompatiblePair_subtype (H K : Subgroup G) (hLE : K ≤ normalizer (H : Set G)) :
    IsRightCompatiblePair H K hLE H.subtype K.subtype := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Gluing `(H.subtype, K.subtype)` recovers `(H ⊔ K).subtype`. -/
@[simp, grind =]
theorem liftSup_isRightCompatiblePair_subtype (H K : Subgroup G)
    (hLE : K ≤ normalizer (H : Set G)) :
    (isRightCompatiblePair_subtype H K hLE).liftSup = (H ⊔ K).subtype :=
  ((isRightCompatiblePair_subtype H K hLE).eq_liftSup (H ⊔ K).subtype rfl rfl).symm

/-- For any right-compatible pair `(f, g)`, `g.range` normalizes `f.range` in `D`. -/
theorem IsRightCompatiblePair.range_right_le_normalizer_range_left
    (hfg : IsRightCompatiblePair H K hLE f g) : g.range ≤ normalizer (f.range : Set D) := by
  rintro _ ⟨b, rfl⟩; rw [mem_normalizer_iff]; intro z
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨(b : G) * a * (b : G)⁻¹, (mem_normalizer_iff.mp (hLE b.2) a).mp a.2⟩,
    ha ▸ hfg.conj_eq b a⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  refine ⟨⟨(b⁻¹ : K) * a * ((b⁻¹ : K) : G)⁻¹, (mem_normalizer_iff.mp (hLE (b⁻¹).2) a).mp a.2⟩, ?_⟩
  rw [hfg.conj_eq b⁻¹ a, ha, map_inv, inv_inv]; simp [mul_assoc]

/-- The range of `hfg.liftSup` is the join `f.range ⊔ g.range`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.range_liftSup (hfg : IsRightCompatiblePair H K hLE f g) :
    hfg.liftSup.range = f.range ⊔ g.range := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_of_right_le_normalizer_left hLE).mp x.2
    rw [show x = ⟨a * b, mul_mem_sup ha hb⟩ from Subtype.ext hab.symm,
      hfg.liftSup_mul ⟨a, ha⟩ ⟨b, hb⟩]
    exact mul_mem_sup ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨inclusion le_sup_left a, hfg.liftSup_left a⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨inclusion le_sup_right b, hfg.liftSup_right b⟩

/-- The underlying set of `hfg.liftSup.range` is the pointwise product `f.range * g.range`. -/
theorem IsRightCompatiblePair.coe_range_liftSup (hfg : IsRightCompatiblePair H K hLE f g) :
    (hfg.liftSup.range : Set D) = (f.range : Set D) * (g.range : Set D) := by
  rw [hfg.range_liftSup,
    coe_mul_of_right_le_normalizer_left _ _ hfg.range_right_le_normalizer_range_left]

/-- `hfg.liftSup` is surjective if and only if `f.range ⊔ g.range = ⊤`. -/
theorem IsRightCompatiblePair.surjective_liftSup_iff (hfg : IsRightCompatiblePair H K hLE f g) :
    Function.Surjective hfg.liftSup ↔ f.range ⊔ g.range = ⊤ := by
  rw [← MonoidHom.range_eq_top, hfg.range_liftSup]

/-- If `K ≤ normalizer (H : Set G)`, then `L ⊓ K ≤ normalizer (H : Set G)` for any `L ≤ G`. -/
theorem inf_right_le_normalizer_of_le (hLE : K ≤ normalizer (H : Set G)) (L : Subgroup G) :
    L ⊓ K ≤ normalizer (H : Set G) := inf_le_right.trans hLE

/-- Dedekind modularity on a right-normalized join: for `H ≤ L` and `L ≤ H ⊔ K` under
`K ≤ normalizer (H : Set G)`, one has `H ⊔ (L ⊓ K) = L`. -/
theorem sup_inf_eq_of_right_le_normalizer {L : Subgroup G} (hLE : K ≤ normalizer (H : Set G))
    (hHL : H ≤ L) (hL : L ≤ H ⊔ K) : H ⊔ (L ⊓ K) = L := by
  refine le_antisymm (sup_le hHL inf_le_left) fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_of_right_le_normalizer_left hLE).mp (hL hx)
  exact mul_mem_sup ha ⟨by simpa using L.mul_mem (L.inv_mem (hHL ha)) hx, hb⟩

/-- Restricting `g` from `K` to `L ⊓ K` yields a right-compatible pair on `(H, L ⊓ K)`. -/
theorem IsRightCompatiblePair.restrict_inf (hfg : IsRightCompatiblePair H K hLE f g)
    (L : Subgroup G) : IsRightCompatiblePair H (L ⊓ K) (inf_right_le_normalizer_of_le hLE L) f
      (g.comp (inclusion inf_le_right)) :=
  ⟨fun b a ↦ hfg.conj_eq ⟨b, b.2.2⟩ a, fun x ↦ hfg.agree ⟨x, x.2.1, x.2.2.2⟩⟩

/-- Gluing `(f, g.comp (inclusion inf_le_right))` agrees with restricting `hfg.liftSup` along
`H ⊔ (L ⊓ K) ≤ H ⊔ K`. -/
theorem IsRightCompatiblePair.liftSup_restrict_inf_eq (hfg : IsRightCompatiblePair H K hLE f g)
    (L : Subgroup G) : (hfg.restrict_inf L).liftSup =
      hfg.liftSup.comp (inclusion (sup_le le_sup_left (inf_le_right.trans le_sup_right))) := by
  symm; refine (hfg.restrict_inf L).eq_liftSup _ ?_ ?_
  · ext a; exact hfg.liftSup_left a
  · ext b; exact hfg.liftSup_right (inclusion inf_le_right b)

/-- For `H ≤ L` and `L ≤ H ⊔ K`, restricting `hfg.liftSup` along `inclusion hL` coincides with
`(hfg.restrict_inf L).liftSup` transported across `H ⊔ (L ⊓ K) = L`. -/
theorem IsRightCompatiblePair.liftSup_comp_inclusion {L : Subgroup G}
    (hfg : IsRightCompatiblePair H K hLE f g) (hHL : H ≤ L) (hL : L ≤ H ⊔ K) :
    hfg.liftSup.comp (inclusion hL) = (hfg.restrict_inf L).liftSup.comp
      (MulEquiv.subgroupCongr (sup_inf_eq_of_right_le_normalizer hLE hHL hL)).symm.toMonoidHom := by
  ext x; rw [hfg.liftSup_restrict_inf_eq L]; rfl

end FunctorialityAndModularity

section Injectivity

variable {G D : Type*} [Group G] [Group D] {H K : Subgroup G} {hLE : K ≤ normalizer (H : Set G)}
  {f : H →* D} {g : K →* D}

/-- `x : ↥(H ⊔ K)` lies in `hfg.liftSup.ker` if and only if `x = a * b` for some `a : H`, `b : K`
with `f a = g b⁻¹`. -/
theorem IsRightCompatiblePair.mem_ker_liftSup_iff (hfg : IsRightCompatiblePair H K hLE f g)
    (x : ↥(H ⊔ K)) :
    x ∈ hfg.liftSup.ker ↔ ∃ (a : H) (b : K), (a : G) * b = (x : G) ∧ f a = g b⁻¹ := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, hab, hfab⟩ ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_of_right_le_normalizer_left hLE).mp x.2
    rw [show x = ⟨a * b, mul_mem_sup ha hb⟩ from Subtype.ext hab.symm,
      hfg.liftSup_mul ⟨a, ha⟩ ⟨b, hb⟩, mul_eq_one_iff_eq_inv, ← map_inv] at hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hx⟩
  · rw [show x = ⟨(a : G) * b, mul_mem_sup a.2 b.2⟩ from Subtype.ext hab.symm,
      hfg.liftSup_mul, hfab, map_inv, inv_mul_cancel]

/-- Pullback injectivity criterion: `hfg.liftSup` is injective if and only if `f` and `g` are
injective and `f a = g b` implies `(a : G) = b` for all `a : H` and `b : K`. -/
theorem IsRightCompatiblePair.injective_liftSup_iff (hfg : IsRightCompatiblePair H K hLE f g) :
    Function.Injective hfg.liftSup ↔ Function.Injective f ∧ Function.Injective g ∧
      ∀ (a : H) (b : K), f a = g b → (a : G) = b := by
  refine ⟨fun hinj ↦ ⟨?_, ?_, fun a b hab ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← hfg.liftSup_comp_left]; exact hinj.comp (inclusion_injective le_sup_left)
  · rw [← hfg.liftSup_comp_right]; exact hinj.comp (inclusion_injective le_sup_right)
  · let z : ↥(H ⊔ K) := ⟨(a : G) * (b⁻¹ : K), mul_mem_sup a.2 (b⁻¹).2⟩
    have hz : hfg.liftSup z = hfg.liftSup 1 := by
      rw [map_one, hfg.liftSup_mul a b⁻¹, hab, map_inv, mul_inv_cancel]
    exact mul_inv_eq_one.mp (congrArg Subtype.val (hinj hz))
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
    obtain ⟨a, b, hab, hfab⟩ := (hfg.mem_ker_liftSup_iff x).mp hx
    rw [mem_bot]; exact Subtype.ext (by simpa [h.2.2 a b⁻¹ hfab] using hab.symm)

end Injectivity

section LiftSupMulEquiv

variable {G D : Type*} [Group G] [Group D] {H K : Subgroup G} {hLE : K ≤ normalizer (H : Set G)}
  {f : H →* D} {g : K →* D} (hfg : IsRightCompatiblePair H K hLE f g)
  (hf : Function.Injective f) (hg : Function.Injective g)
  (hoverlap : ∀ (a : H) (b : K), f a = g b → (a : G) = b) (hsurj : f.range ⊔ g.range = ⊤)

/-- Join isomorphism theorem: under injectivity of `f` and `g`, `f a = g b → (a : G) = b`, and
`f.range ⊔ g.range = ⊤`, `hfg.liftSup` upgrades to `↥(H ⊔ K) ≃* D`. -/
noncomputable def IsRightCompatiblePair.liftSupMulEquiv : ↥(H ⊔ K) ≃* D :=
  MulEquiv.ofBijective hfg.liftSup
    ⟨hfg.injective_liftSup_iff.mpr ⟨hf, hg, hoverlap⟩, hfg.surjective_liftSup_iff.mpr hsurj⟩

/-- Explicit unfolding formula for `Subgroup.IsRightCompatiblePair.liftSupMulEquiv`. -/
theorem IsRightCompatiblePair.liftSupMulEquiv_def :
    hfg.liftSupMulEquiv hf hg hoverlap hsurj = MulEquiv.ofBijective hfg.liftSup
      ⟨hfg.injective_liftSup_iff.mpr ⟨hf, hg, hoverlap⟩, hfg.surjective_liftSup_iff.mpr hsurj⟩ :=
  rfl

/-- Coercing `hfg.liftSupMulEquiv` to a `MonoidHom` recovers `hfg.liftSup`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.coe_liftSupMulEquiv :
    (hfg.liftSupMulEquiv hf hg hoverlap hsurj : ↥(H ⊔ K) →* D) = hfg.liftSup := rfl

/-- Underlying `MonoidHom` of `Subgroup.IsRightCompatiblePair.liftSupMulEquiv`. -/
theorem IsRightCompatiblePair.liftSupMulEquiv_toMonoidHom :
    (hfg.liftSupMulEquiv hf hg hoverlap hsurj).toMonoidHom = hfg.liftSup := rfl

/-- Evaluating `hfg.liftSupMulEquiv` on `a * b` (`a : H`, `b : K`) yields `f a * g b`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSupMulEquiv_mul (a : H) (b : K) :
    hfg.liftSupMulEquiv hf hg hoverlap hsurj ⟨(a : G) * b, mul_mem_sup a.2 b.2⟩ = f a * g b :=
  hfg.liftSup_mul a b

/-- Restricting `hfg.liftSupMulEquiv` to `a : H` via `inclusion le_sup_left` recovers `f a`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSupMulEquiv_left (a : H) :
    hfg.liftSupMulEquiv hf hg hoverlap hsurj (inclusion le_sup_left a) = f a := hfg.liftSup_left a

/-- Restricting `hfg.liftSupMulEquiv` to `b : K` via `inclusion le_sup_right` recovers `g b`. -/
@[simp, grind =]
theorem IsRightCompatiblePair.liftSupMulEquiv_right (b : K) :
    hfg.liftSupMulEquiv hf hg hoverlap hsurj (inclusion le_sup_right b) = g b :=
  hfg.liftSup_right b

end LiftSupMulEquiv

section NormalizerDiamondSubgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Under `K ≤ normalizer (H : Set G)`, `(H ⊓ K).subgroupOf K` is normal in `K`. -/
@[to_additive /-- Under `K ≤ normalizer (H : Set G)`, `(H ⊓ K).addSubgroupOf K` is normal in
`K`. -/]
theorem normal_inf_subgroupOf_of_right_le_normalizer (hLE : K ≤ normalizer (H : Set G)) :
    ((H ⊓ K).subgroupOf K).Normal :=
  inf_subgroupOf_right H K ▸ normal_subgroupOf_of_le_normalizer hLE

/-- Under `K ≤ normalizer (H : Set G)`, `H.subgroupOf (H ⊔ K)` is normal in `H ⊔ K`. -/
@[to_additive /-- Under `K ≤ normalizer (H : Set G)`, `H.addSubgroupOf (H ⊔ K)` is normal in
`H ⊔ K`. -/]
theorem normal_subgroupOf_sup_of_right_le_normalizer (hLE : K ≤ normalizer (H : Set G)) :
    (H.subgroupOf (H ⊔ K)).Normal :=
  (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr (sup_le H.le_normalizer hLE)

end NormalizerDiamondSubgroup

end Subgroup

namespace QuotientGroup

section NormalizerDiamond

variable {G : Type*} [Group G] (H K : Subgroup G) (hLE : K ≤ Subgroup.normalizer (H : Set G))

/-- Right-normalizer second isomorphism theorem: if `K ≤ Subgroup.normalizer (H : Set G)`,
composing `Subgroup.inclusion le_sup_right : K →* ↥(H ⊔ K)` with `QuotientGroup.mk'` induces a
canonical group isomorphism `K ⧸ (H ⊓ K).subgroupOf K ≃* ↥(H ⊔ K) ⧸ H.subgroupOf (H ⊔ K)`. -/
noncomputable def quotientInfRightNormalizerMulEquiv :
    have := Subgroup.normal_inf_subgroupOf_of_right_le_normalizer hLE
    have := Subgroup.normal_subgroupOf_sup_of_right_le_normalizer hLE
    K ⧸ (H ⊓ K).subgroupOf K ≃* ↥(H ⊔ K) ⧸ H.subgroupOf (H ⊔ K) := by
  have := Subgroup.normal_inf_subgroupOf_of_right_le_normalizer hLE
  have := Subgroup.normal_subgroupOf_sup_of_right_le_normalizer hLE
  let φ : K →* ↥(H ⊔ K) ⧸ H.subgroupOf (H ⊔ K) :=
    (mk' (H.subgroupOf (H ⊔ K))).comp (Subgroup.inclusion le_sup_right)
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_right_le_normalizer_left hLE).mp hg
    refine ⟨⟨b, hb⟩, ?_⟩
    change mk (Subgroup.inclusion le_sup_right ⟨b, hb⟩) = mk ⟨a * b, hg⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp (hLE (K.inv_mem hb)) a).mp ha
  have hker : (H ⊓ K).subgroupOf K = φ.ker := by ext ⟨b, _⟩; simp [φ, Subgroup.mem_subgroupOf]
  exact (quotientMulEquivOfEq hker).trans (quotientKerEquivOfSurjective φ hsurj)

/-- Defining homomorphism characterization of `QuotientGroup.quotientInfRightNormalizerMulEquiv`
along the quotient projection `mk'`. -/
theorem quotientInfRightNormalizerMulEquiv_def :
    have := Subgroup.normal_inf_subgroupOf_of_right_le_normalizer hLE
    have := Subgroup.normal_subgroupOf_sup_of_right_le_normalizer hLE
    (quotientInfRightNormalizerMulEquiv H K hLE).toMonoidHom.comp (mk' ((H ⊓ K).subgroupOf K)) =
      (mk' (H.subgroupOf (H ⊔ K))).comp (Subgroup.inclusion le_sup_right) := rfl

/-- `QuotientGroup.quotientInfRightNormalizerMulEquiv` maps `mk b` (`b : K`) to
`mk (Subgroup.inclusion le_sup_right b)`. -/
@[simp, grind =]
theorem quotientInfRightNormalizerMulEquiv_mk (b : K) :
    quotientInfRightNormalizerMulEquiv H K hLE (mk b : K ⧸ (H ⊓ K).subgroupOf K) =
      mk (Subgroup.inclusion (le_sup_right : K ≤ H ⊔ K) b) := rfl

/-- The inverse of `QuotientGroup.quotientInfRightNormalizerMulEquiv` maps
`mk (Subgroup.inclusion le_sup_right b)` back to `mk b`. -/
@[simp]
theorem quotientInfRightNormalizerMulEquiv_symm_mk_inclusion (b : K) :
    have := Subgroup.normal_inf_subgroupOf_of_right_le_normalizer hLE
    have := Subgroup.normal_subgroupOf_sup_of_right_le_normalizer hLE
    (quotientInfRightNormalizerMulEquiv H K hLE).symm
      (mk (Subgroup.inclusion (le_sup_right : K ≤ H ⊔ K) b)) =
      (mk b : K ⧸ (H ⊓ K).subgroupOf K) := by
  have := Subgroup.normal_inf_subgroupOf_of_right_le_normalizer hLE
  have := Subgroup.normal_subgroupOf_sup_of_right_le_normalizer hLE
  exact (quotientInfRightNormalizerMulEquiv H K hLE).symm_apply_apply (mk b)

end NormalizerDiamond

end QuotientGroup

namespace Subgroup

section NormalizerDiamondIndex

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Under `K ≤ normalizer (H : Set G)`, `(H.subgroupOf (H ⊔ K)).index` equals
`((H ⊓ K).subgroupOf K).index` unconditionally in `ℕ`. -/
theorem index_subgroupOf_sup_of_right_le_normalizer (hLE : K ≤ normalizer (H : Set G)) :
    (H.subgroupOf (H ⊔ K)).index = ((H ⊓ K).subgroupOf K).index := by
  have := normal_inf_subgroupOf_of_right_le_normalizer hLE
  have := normal_subgroupOf_sup_of_right_le_normalizer hLE
  exact Nat.card_congr (QuotientGroup.quotientInfRightNormalizerMulEquiv H K hLE).symm.toEquiv

/-- Under `K ≤ normalizer (H : Set G)`, `H.relIndex (H ⊔ K) = H.relIndex K` unconditionally in `ℕ`,
generalizing `Subgroup.relIndex_sup_left` from global normality of `H` to `K ≤ normalizer H`. -/
theorem relIndex_sup_of_right_le_normalizer (hLE : K ≤ normalizer (H : Set G)) :
    H.relIndex (H ⊔ K) = H.relIndex K := by
  rw [relIndex, relIndex, ← inf_subgroupOf_right H K]
  exact index_subgroupOf_sup_of_right_le_normalizer hLE

end NormalizerDiamondIndex

section Witnesses

/-- The order-`4` rotation subgroup `⟨r 1⟩` of `DihedralGroup 4`. -/
def dihedralFourRotJoinSubgroup : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)

/-- An element of `DihedralGroup 4` belongs to `dihedralFourRotJoinSubgroup` iff it is a rotation
`DihedralGroup.r i`. -/
theorem mem_dihedralFourRotJoinSubgroup_iff (x : DihedralGroup 4) :
    x ∈ dihedralFourRotJoinSubgroup ↔ ∃ i : ZMod 4, x = DihedralGroup.r i := by
  rw [dihedralFourRotJoinSubgroup, mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ DihedralGroup.r_one_zpow k⟩, fun ⟨i, hi⟩ ↦ ⟨i.val, ?_⟩⟩
  rw [hi, DihedralGroup.r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The order-`4` Klein subgroup `⟨r 2, sr 0⟩` of `DihedralGroup 4`. -/
def dihedralFourKleinJoinSubgroup : Subgroup (DihedralGroup 4) :=
  closure {DihedralGroup.r 2, DihedralGroup.sr 0}

/-- In `DihedralGroup 4`, `⟨r 2, sr 0⟩` normalizes `⟨r 1⟩`. -/
theorem dihedralFourJoin_right_le_normalizer : dihedralFourKleinJoinSubgroup ≤
    normalizer (dihedralFourRotJoinSubgroup : Set (DihedralGroup 4)) := by
  rw [dihedralFourKleinJoinSubgroup, closure_le]; rintro g (rfl | rfl)
  · exact le_normalizer ((mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨2, rfl⟩)
  · rw [SetLike.mem_coe, mem_normalizer_iff]; intro h
    simp only [mem_dihedralFourRotJoinSubgroup_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨-i, by simp [hi]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    cases h with | r j => exact ⟨j, rfl⟩ | sr j => simp at hi

/-- The intersection `⟨r 1⟩ ⊓ ⟨r 2, sr 0⟩` in `DihedralGroup 4` is nontrivial (`r 2 ≠ 1`). -/
theorem dihedralFourJoin_inf_ne_bot :
    dihedralFourRotJoinSubgroup ⊓ dihedralFourKleinJoinSubgroup ≠ ⊥ := by
  intro hbot
  have hmem : DihedralGroup.r 2 ∈ dihedralFourRotJoinSubgroup ⊓ dihedralFourKleinJoinSubgroup :=
    ⟨(mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨2, rfl⟩, subset_closure (Set.mem_insert _ _)⟩
  rw [hbot, mem_bot, ← DihedralGroup.r_zero] at hmem
  injection hmem with h20; exact absurd h20 (by decide)

/-- The join `⟨r 1⟩ ⊔ ⟨r 2, sr 0⟩` equals `⊤` in `DihedralGroup 4`. -/
theorem dihedralFourJoin_sup_eq_top :
    dihedralFourRotJoinSubgroup ⊔ dihedralFourKleinJoinSubgroup = ⊤ := by
  rw [eq_top_iff']; rintro (i | i)
  · exact mem_sup_left ((mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨i, rfl⟩)
  · have hsr0 : DihedralGroup.sr 0 ∈ dihedralFourRotJoinSubgroup ⊔ dihedralFourKleinJoinSubgroup :=
      mem_sup_right (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa using mul_mem hsr0 (mem_sup_left ((mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨i, rfl⟩))

/-- Homomorphism on `dihedralFourRotJoinSubgroup = ⟨r 1⟩` sending `r i` to `ofAdd (i mod 2)`. -/
def dihedralFourRotJoinHom : dihedralFourRotJoinSubgroup →* Multiplicative (ZMod 2) where
  toFun x := match x.1 with
    | .r i => Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) i) | .sr _ => 1
  map_one' := by change Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) 0) = 1; simp
  map_mul' x y := by
    obtain ⟨i, hi⟩ := (mem_dihedralFourRotJoinSubgroup_iff x.1).mp x.2
    obtain ⟨j, hj⟩ := (mem_dihedralFourRotJoinSubgroup_iff y.1).mp y.2
    have hxy : (x * y).1 = DihedralGroup.r (i + j) := by
      change x.1 * y.1 = _; rw [hi, hj, DihedralGroup.r_mul_r]
    change (match (x * y).1 with
      | .r k => Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) k) | .sr _ => 1) =
      (match x.1 with
        | .r k => Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) k) | .sr _ => 1) *
      (match y.1 with
        | .r k => Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) k) | .sr _ => 1)
    rw [hxy, hi, hj]; simp only [map_add, ofAdd_add]

/-- `dihedralFourRotJoinHom` maps each rotation `DihedralGroup.r i` to
`Multiplicative.ofAdd (i mod 2)`. -/
@[simp, grind =]
theorem dihedralFourRotJoinHom_r (i : ZMod 4) :
    dihedralFourRotJoinHom ⟨DihedralGroup.r i,
      (mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨i, rfl⟩⟩ =
      Multiplicative.ofAdd (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) i) := rfl

/-- Homomorphism on `dihedralFourKleinJoinSubgroup = ⟨r 2, sr 0⟩` sending `r 2 ↦ 1` and
`sr 0 ↦ ofAdd 1`. -/
def dihedralFourKleinJoinHom : dihedralFourKleinJoinSubgroup →* Multiplicative (ZMod 2) where
  toFun x := match x.1 with | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with ⟨a, _⟩; rcases y with ⟨b, _⟩; cases a <;> cases b
    · exact (mul_one 1).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
      rw [← ofAdd_add]; decide

/-- `dihedralFourKleinJoinHom` maps every rotation in `dihedralFourKleinJoinSubgroup` to `1`. -/
@[simp, grind =]
theorem dihedralFourKleinJoinHom_r {i : ZMod 4}
    (hi : DihedralGroup.r i ∈ dihedralFourKleinJoinSubgroup) :
    dihedralFourKleinJoinHom ⟨DihedralGroup.r i, hi⟩ = 1 := rfl

/-- `dihedralFourKleinJoinHom` maps every reflection in `dihedralFourKleinJoinSubgroup` to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem dihedralFourKleinJoinHom_sr {i : ZMod 4}
    (hi : DihedralGroup.sr i ∈ dihedralFourKleinJoinSubgroup) :
    dihedralFourKleinJoinHom ⟨DihedralGroup.sr i, hi⟩ = Multiplicative.ofAdd 1 := rfl

private lemma mem_dihedralFourKleinJoinSubgroup_even {i : ZMod 4}
    (h : DihedralGroup.r i ∈ dihedralFourKleinJoinSubgroup) :
    ZMod.castHom ⟨2, rfl⟩ (ZMod 2) i = 0 := by
  let P : Subgroup (DihedralGroup 4) :=
    { carrier := {g | match g with
        | .r j => ZMod.castHom ⟨2, rfl⟩ (ZMod 2) j = 0
        | .sr j => ZMod.castHom ⟨2, rfl⟩ (ZMod 2) j = 0}
      mul_mem' := by intro a b ha hb; cases a <;> cases b <;> simp_all
      one_mem' := by change ZMod.castHom ⟨2, rfl⟩ (ZMod 2) 0 = 0; simp
      inv_mem' := by intro a ha; cases a <;> simp_all }
  have hle : dihedralFourKleinJoinSubgroup ≤ P := by
    rw [dihedralFourKleinJoinSubgroup, closure_le]; rintro g (rfl | rfl)
    · change ZMod.castHom ⟨2, rfl⟩ (ZMod 2) 2 = 0; decide
    · change ZMod.castHom ⟨2, rfl⟩ (ZMod 2) 0 = 0; decide
  exact (hle h : ZMod.castHom ⟨2, rfl⟩ (ZMod 2) i = 0)

/-- In `DihedralGroup 4`, `dihedralFourRotJoinHom` and `dihedralFourKleinJoinHom` form a
right-compatible pair despite `H ⊓ K ≠ ⊥`. -/
theorem isRightCompatiblePair_dihedralFourJoin :
    IsRightCompatiblePair dihedralFourRotJoinSubgroup dihedralFourKleinJoinSubgroup
      dihedralFourJoin_right_le_normalizer dihedralFourRotJoinHom dihedralFourKleinJoinHom := by
  refine ⟨fun b a ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (mem_dihedralFourRotJoinSubgroup_iff a.1).mp a.2
    rw [mul_inv_cancel_comm (dihedralFourKleinJoinHom b) (dihedralFourRotJoinHom a)]
    rcases b with ⟨bval, hb⟩
    cases bval with
    | r j =>
      apply congrArg dihedralFourRotJoinHom; apply Subtype.ext
      change DihedralGroup.r j * a.1 * (DihedralGroup.r j)⁻¹ = a.1; rw [hi]; simp
    | sr j =>
      have hconj : (⟨(⟨DihedralGroup.sr j, hb⟩ : dihedralFourKleinJoinSubgroup) * a.1 *
          ((⟨DihedralGroup.sr j, hb⟩ : dihedralFourKleinJoinSubgroup) : DihedralGroup 4)⁻¹,
          (mem_normalizer_iff.mp (dihedralFourJoin_right_le_normalizer hb) a.1).mp a.2⟩ :
          dihedralFourRotJoinSubgroup) =
          ⟨DihedralGroup.r (-i), (mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨-i, rfl⟩⟩ := by
        apply Subtype.ext; change DihedralGroup.sr j * a.1 * (DihedralGroup.sr j)⁻¹ = _
        rw [hi]; simp
      rw [hconj, show a = ⟨DihedralGroup.r i,
        (mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨i, rfl⟩⟩ from Subtype.ext hi,
        dihedralFourRotJoinHom_r, dihedralFourRotJoinHom_r, map_neg, CharTwo.neg_eq]
  · obtain ⟨i, hi⟩ := (mem_dihedralFourRotJoinSubgroup_iff x.1).mp x.2.1
    have hxK : DihedralGroup.r i ∈ dihedralFourKleinJoinSubgroup := hi ▸ x.2.2
    rw [show (⟨x.1, x.2.1⟩ : dihedralFourRotJoinSubgroup) =
        ⟨DihedralGroup.r i, (mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨i, rfl⟩⟩ from
        Subtype.ext hi,
      show (⟨x.1, x.2.2⟩ : dihedralFourKleinJoinSubgroup) = ⟨DihedralGroup.r i, hxK⟩ from
        Subtype.ext hi,
      dihedralFourRotJoinHom_r, dihedralFourKleinJoinHom_r,
      mem_dihedralFourKleinJoinSubgroup_even hxK, ofAdd_zero]

/-- In `DihedralGroup 4`, `dihedralFourKleinJoinHom` and `dihedralFourRotJoinHom` form a
left-compatible pair via swapping the factors of `isRightCompatiblePair_dihedralFourJoin`. -/
theorem isLeftCompatiblePair_dihedralFourJoin :
    IsLeftCompatiblePair dihedralFourKleinJoinSubgroup dihedralFourRotJoinSubgroup
      dihedralFourJoin_right_le_normalizer dihedralFourKleinJoinHom dihedralFourRotJoinHom :=
  isRightCompatiblePair_dihedralFourJoin.toLeftCompatiblePair_swap

/-- The glued homomorphism on `DihedralGroup 4` from `isRightCompatiblePair_dihedralFourJoin` is
surjective onto `Multiplicative (ZMod 2)`. -/
theorem surjective_liftSup_dihedralFourJoin :
    Function.Surjective isRightCompatiblePair_dihedralFourJoin.liftSup := by
  intro y; obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
  match z with
  | ⟨0, _⟩ => exact ⟨1, map_one _⟩
  | ⟨1, hlt⟩ =>
    refine ⟨inclusion le_sup_left ⟨DihedralGroup.r 1,
      (mem_dihedralFourRotJoinSubgroup_iff _).mpr ⟨1, rfl⟩⟩, ?_⟩
    have hz : (⟨1, hlt⟩ : ZMod 2) = 1 := rfl
    rw [hz, IsRightCompatiblePair.liftSup_left, dihedralFourRotJoinHom_r]; decide

/-- Example on `DihedralGroup 4`: `K ≤ normalizer H`, `H ⊓ K ≠ ⊥`, `H ⊔ K = ⊤`, and a
right-compatible pair into `Multiplicative (ZMod 2)` with surjective glued homomorphism. -/
theorem exists_nondisjoint_surjective_liftSup_dihedralFour :
    ∃ (H K : Subgroup (DihedralGroup 4)) (hLE : K ≤ normalizer (H : Set (DihedralGroup 4)))
      (f : H →* Multiplicative (ZMod 2)) (g : K →* Multiplicative (ZMod 2))
      (hfg : IsRightCompatiblePair H K hLE f g),
      H ⊓ K ≠ ⊥ ∧ H ⊔ K = ⊤ ∧ Function.Surjective hfg.liftSup :=
  ⟨dihedralFourRotJoinSubgroup, dihedralFourKleinJoinSubgroup,
    dihedralFourJoin_right_le_normalizer, dihedralFourRotJoinHom, dihedralFourKleinJoinHom,
    isRightCompatiblePair_dihedralFourJoin, dihedralFourJoin_inf_ne_bot,
    dihedralFourJoin_sup_eq_top, surjective_liftSup_dihedralFourJoin⟩

/-- The coordinate subgroups `(inl).range` and `(inr).range` of `(Multiplicative (ZMod 2))²` have
trivial intersection. -/
theorem zmodTwoProdJoin_inf_eq_bot :
    (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range ⊓
      (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range = ⊥ := by
  ext ⟨u, v⟩; constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rw [mem_bot]; ext
    · exact (congrArg Prod.fst hb).symm
    · exact (congrArg Prod.snd ha).symm
  · intro hx; rw [mem_bot.mp hx]; exact ⟨one_mem _, one_mem _⟩

/-- The coordinate subgroups `(inl).range` and `(inr).range` generate
`(Multiplicative (ZMod 2))²`. -/
theorem zmodTwoProdJoin_sup_eq_top :
    (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range ⊔
      (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range = ⊤ := by
  rw [eq_top_iff']; intro ⟨u, v⟩
  rw [show (u, v) = (u, (1 : Multiplicative (ZMod 2))) * (1, v) by simp]
  exact mul_mem_sup ⟨u, rfl⟩ ⟨v, rfl⟩

/-- On `(Multiplicative (ZMod 2))²`, the restricted coordinate projections on `(inl).range` and
`(inr).range` form a right-compatible pair into `Multiplicative (ZMod 2)`. -/
theorem isRightCompatiblePair_zmodTwoProdJoin :
    IsRightCompatiblePair
      (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range
      (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range
      le_normalizer_of_normal
      ((MonoidHom.fst _ _).comp
        (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range.subtype)
      ((MonoidHom.snd _ _).comp
        (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range.subtype) := by
  refine IsRightCompatiblePair.of_disjoint le_normalizer_of_normal
    (disjoint_iff.mpr zmodTwoProdJoin_inf_eq_bot) fun b a ↦ ?_
  change (b.1 * a.1 * b.1⁻¹).1 = b.1.2 * a.1.1 * b.1.2⁻¹
  rw [mul_inv_cancel_comm b.1 a.1, mul_inv_cancel_comm b.1.2 a.1.1]

/-- Despite `H ⊓ K = ⊥` and injective factor maps, `isRightCompatiblePair_zmodTwoProdJoin.liftSup`
is not injective because the overlap condition fails at `(ofAdd 1, 1)` and `(1, ofAdd 1)`. -/
theorem not_injective_liftSup_zmodTwoProdJoin :
    ¬ Function.Injective isRightCompatiblePair_zmodTwoProdJoin.liftSup := by
  intro hinj
  let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let a : (MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range :=
    ⟨(c, 1), ⟨c, rfl⟩⟩
  let b : (MonoidHom.inr (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).range :=
    ⟨(1, c), ⟨c, rfl⟩⟩
  have hcc : c * c = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; decide
  have hval : isRightCompatiblePair_zmodTwoProdJoin.liftSup ⟨(a : _) * b, mul_mem_sup a.2 b.2⟩ =
      isRightCompatiblePair_zmodTwoProdJoin.liftSup 1 := by
    rw [map_one, IsRightCompatiblePair.liftSup_mul]; exact hcc
  have heq : c * 1 = 1 := congrArg (fun z ↦ z.1.1) (hinj hval)
  rw [mul_one] at heq; exact (by decide : c ≠ 1) heq

/-- Example on `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`: `H ⊓ K = ⊥`,
`H ⊔ K = ⊤`, and injective right-compatible `f, g` whose glued map is not injective. -/
theorem exists_disjoint_injective_factors_not_injective_liftSup :
    ∃ (H K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (hLE : K ≤ normalizer (H : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))))
      (f : H →* Multiplicative (ZMod 2)) (g : K →* Multiplicative (ZMod 2))
      (hfg : IsRightCompatiblePair H K hLE f g),
      H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ ∧ Function.Injective f ∧ Function.Injective g ∧
        ¬ Function.Injective hfg.liftSup := by
  refine ⟨_, _, le_normalizer_of_normal, _, _, isRightCompatiblePair_zmodTwoProdJoin,
    zmodTwoProdJoin_inf_eq_bot, zmodTwoProdJoin_sup_eq_top, ?_, ?_,
    not_injective_liftSup_zmodTwoProdJoin⟩
  · rintro ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩ (h : u₁ = u₂); subst h; rfl
  · rintro ⟨_, ⟨v₁, rfl⟩⟩ ⟨_, ⟨v₂, rfl⟩⟩ (h : v₁ = v₂); subst h; rfl

/-- Non-tautology negative witness for `Subgroup.IsRightCompatiblePair` on
`Multiplicative (ZMod 2)`. -/
theorem not_isRightCompatiblePair_zmodTwo_top :
    ¬ IsRightCompatiblePair (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤ le_normalizer_of_normal
      (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype 1 :=
  fun hfg ↦ absurd (hfg.agree ⟨Multiplicative.ofAdd 1, mem_top _, mem_top _⟩) (by decide)

/-- Non-tautology negative witness for `Subgroup.IsLeftCompatiblePair` on
`Multiplicative (ZMod 2)`. -/
theorem not_isLeftCompatiblePair_zmodTwo_top :
    ¬ IsLeftCompatiblePair (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤ le_normalizer_of_normal
      (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype 1 :=
  fun hfg ↦ absurd (hfg.agree ⟨Multiplicative.ofAdd 1, mem_top _, mem_top _⟩) (by decide)

end Witnesses

end Subgroup
