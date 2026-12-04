module

public import PaperLib.Algebra.Lie.CrossedModule
public import PaperLib.Geometry.Manifold.VBGroupoid.LAGroupoid

/-!
# Ortiz–Waldron Crossed Module of an LA-Groupoid

This module constructs the canonical strict Lie 2-algebra (differential crossed module of Lie
algebras) associated with an $\mathcal{LA}$-groupoid `L` following Ortiz–Waldron:

* `LAGroupoid.coreSections`: the `R`-Lie algebra of admissible core sections `c` whose right
  translation `c^r` lies in `secV`, with Lie bracket characterized by `(⁅c₁, c₂⁆)^r = ⁅c₁^r, c₂^r⁆`.
* `LAGroupoid.rCoreSectionLieHom`: right core translation as an injective Lie algebra homomorphism
  `L.coreSections →ₗ⁅R⁆ L.ArrowSections`.
* `LAGroupoid.lie_lCoreSection_rCoreSection` and `LAGroupoid.lCoreSection_lie`: commutativity of
  left- and right-invariant core sections and the Lie anti-homomorphism property of `c ↦ c^l`.
* `LAGroupoid.coreAnchorLieHom` and `LAGroupoid.coreDiffLieHom`: the core-anchor and core
  differential `c ↦ c^r - c^l` as Lie algebra homomorphisms.
* `LAGroupoid.multAct`, `LAGroupoid.multActCore`, and `LAGroupoid.crossedModule`: the derivation
  action of multiplicative sections on core sections and the resulting
  `LieAlgebra.CrossedModule R L.coreSections L.multSections`.

## Main declarations

* `LAGroupoid.coreSections`, `LAGroupoid.rCoreSec`, `LAGroupoid.lCoreSec`,
  `LAGroupoid.lCoreSection_mem_secV`, `LAGroupoid.rCoreSectionLieHom`,
  `LAGroupoid.lie_lCoreSection_rCoreSection`, `LAGroupoid.lCoreSection_lie`,
  `LAGroupoid.coreAnchorLieHom`, `LAGroupoid.coreDiffLieHom`, `LAGroupoid.multAct`,
  `LAGroupoid.multActCore`, `LAGroupoid.crossedModule`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace LAGroupoid

section CrossedModule

variable {R : Type*} [CommRing R] {M : Type u} [Groupoid.{v} M]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  {V : ∀ {x y : M}, (x ⟶ y) → Type*} [∀ {x y} (g : x ⟶ y), AddCommGroup (V g)]
  [∀ {x y} (g : x ⟶ y), Module R (V g)]
  {secE : Submodule R (∀ x : M, E x)}
  {secV : Submodule R (∀ (x y : M) (g : x ⟶ y), V g)}
  (L : LAGroupoid R M E V secE secV)

/-- The `R`-submodule of admissible core sections `c` whose right translation `c^r` lies in
`secV`. -/
def coreSections : Submodule R (∀ x : M, L.core x) where
  carrier := { c | L.rCoreSection c ∈ secV }
  add_mem' {a b} ha hb := by
    change L.rCoreSection (a + b) ∈ secV
    rw [L.rCoreSection_add]; exact secV.add_mem ha hb
  zero_mem' := by
    change L.rCoreSection (0 : ∀ x, L.core x) ∈ secV
    have hz : L.rCoreSection (0 : ∀ x, L.core x) = 0 := by funext x y g; exact map_zero _
    rw [hz]; exact secV.zero_mem
  smul_mem' r {c} ha := by
    change L.rCoreSection (r • c) ∈ secV
    rw [L.rCoreSection_smul]; exact secV.smul_mem r ha

/-- Membership criterion for `L.coreSections`. -/
@[simp] theorem mem_coreSections_iff (c : ∀ x : M, L.core x) :
    c ∈ L.coreSections ↔ L.rCoreSection c ∈ secV := Iff.rfl

/-- Right-invariant arrow section in `L.ArrowSections` associated with a core section. -/
def rCoreSec (c : L.coreSections) : L.ArrowSections := ⟨⟨L.rCoreSection c.1, c.2⟩⟩

/-- Pointwise evaluation of `L.rCoreSec`. -/
@[simp] theorem rCoreSec_apply (c : L.coreSections) {x y : M} (g : x ⟶ y) :
    L.arrowFun (L.rCoreSec c) x y g = L.rCoreTrans g (c.1 y) := rfl

/-- Left-invariant arrow section of an admissible core section lies in `secV`. -/
theorem lCoreSection_mem_secV (c : L.coreSections) : L.lCoreSection c.1 ∈ secV := by
  have h := secV.neg_mem (L.inv_mem_secV c.2)
  rwa [L.invSection_rCoreSection, neg_neg] at h

/-- Left-invariant arrow section in `L.ArrowSections` associated with a core section. -/
def lCoreSec (c : L.coreSections) : L.ArrowSections :=
  ⟨⟨L.lCoreSection c.1, L.lCoreSection_mem_secV c⟩⟩

/-- `rCoreSec` is injective. -/
theorem rCoreSec_injective : Function.Injective L.rCoreSec :=
  fun _ _ h ↦ Subtype.ext (L.rCoreSection_injective (congrArg L.arrowFun h))

/-- `rCoreSec` preserves addition. -/
theorem rCoreSec_add (c₁ c₂ : L.coreSections) :
    L.rCoreSec (c₁ + c₂) = L.rCoreSec c₁ + L.rCoreSec c₂ :=
  L.arrowSections_ext (L.rCoreSection_add c₁.1 c₂.1)

/-- `rCoreSec` preserves subtraction. -/
theorem rCoreSec_sub (c₁ c₂ : L.coreSections) :
    L.rCoreSec (c₁ - c₂) = L.rCoreSec c₁ - L.rCoreSec c₂ :=
  L.arrowSections_ext (by funext x y g; exact map_sub (L.rCoreTrans g) _ _)

/-- `rCoreSec` preserves scalar multiplication. -/
theorem rCoreSec_smul (r : R) (c : L.coreSections) :
    L.rCoreSec (r • c) = r • L.rCoreSec c :=
  L.arrowSections_ext (L.rCoreSection_smul r c.1)

/-- `rCoreSec` maps `0` to `0`. -/
theorem rCoreSec_zero : L.rCoreSec 0 = 0 :=
  L.arrowSections_ext (by funext x y g; exact map_zero _)

/-- Any admissible arrow section `w` satisfying `IsMulRelated 0 w w` is `rCoreSec c` for an
admissible core section `c`. -/
theorem exists_coreSection_of_isMulRelated_zero_left {w : L.ArrowSections}
    (hw : L.IsMulRelated 0 (L.arrowFun w) (L.arrowFun w)) :
    ∃ c : L.coreSections, L.rCoreSec c = w := by
  obtain ⟨c, hc⟩ := L.eq_rCoreSection_of_isMulRelated_zero_left hw
  exact ⟨⟨c, show L.rCoreSection c ∈ secV from hc ▸ w.val.2⟩, L.arrowSections_ext hc.symm⟩

/-- The bracket of two right-invariant core sections is multiplication-related to `0` on the
left. -/
theorem isMulRelated_zero_lie_rCoreSec (c₁ c₂ : L.coreSections) :
    L.IsMulRelated 0 (L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆)
      (L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆) := by
  have h : L.IsMulRelated (L.bracketV 0 0).1
      (L.bracketV (L.rCoreSec c₁).val (L.rCoreSec c₂).val).1
      (L.bracketV (L.rCoreSec c₁).val (L.rCoreSec c₂).val).1 :=
    L.mul_related_lie (u₁ := 0) (v₁ := (L.rCoreSec c₁).val) (w₁ := (L.rCoreSec c₁).val)
      (u₂ := 0) (v₂ := (L.rCoreSec c₂).val) (w₂ := (L.rCoreSec c₂).val)
      (L.isMulRelated_zero_rCoreSection c₁.1) (L.isMulRelated_zero_rCoreSection c₂.1)
  have h0 : (L.bracketV 0 0).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  rw [h0] at h
  rw [L.arrowFun_lie]
  intro x y z g h'
  exact h g h'

/-- Pointwise Lie bracket on `L.coreSections`, uniquely characterized by
`(⁅c₁, c₂⁆)^r = ⁅c₁^r, c₂^r⁆`. -/
instance instBracketCoreSections {L : LAGroupoid R M E V secE secV} :
    Bracket L.coreSections L.coreSections where
  bracket c₁ c₂ :=
    let hmul : L.IsMulRelated 0 (L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆)
        (L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆) :=
      L.isMulRelated_zero_lie_rCoreSec c₁ c₂
    ⟨fun x ↦ ⟨L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆ x x (𝟙 x), by
        obtain ⟨h0, _⟩ := hmul (𝟙 x) (𝟙 x); simpa using h0.symm⟩,
     by
      obtain ⟨c, hc⟩ := L.exists_coreSection_of_isMulRelated_zero_left hmul
      have hce : c.1 = fun x ↦ ⟨L.arrowFun ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆ x x (𝟙 x), by
          obtain ⟨h0, _⟩ := hmul (𝟙 x) (𝟙 x); simpa using h0.symm⟩ := by
        funext x; apply Subtype.ext
        have hx := congrFun (congrFun (congrFun (congrArg L.arrowFun hc) x) x) (𝟙 x)
        rw [L.rCoreSec_apply, L.rCoreTrans_id] at hx
        exact hx
      change L.rCoreSection _ ∈ secV
      rw [← hce]; exact c.2⟩

/-- Right core translation preserves the Lie bracket:
`rCoreSec ⁅c₁, c₂⁆ = ⁅rCoreSec c₁, rCoreSec c₂⁆`. -/
theorem rCoreSec_lie (c₁ c₂ : L.coreSections) :
    L.rCoreSec ⁅c₁, c₂⁆ = ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆ := by
  obtain ⟨c, hc⟩ := L.exists_coreSection_of_isMulRelated_zero_left
    (L.isMulRelated_zero_lie_rCoreSec c₁ c₂)
  have hce : c = ⁅c₁, c₂⁆ := by
    apply Subtype.ext; funext x; apply Subtype.ext
    have hx := congrFun (congrFun (congrFun (congrArg L.arrowFun hc) x) x) (𝟙 x)
    rw [L.rCoreSec_apply, L.rCoreTrans_id] at hx
    exact hx
  rw [← hce, hc]

/-- `LieRing` structure on `L.coreSections` induced from `L.ArrowSections` via `rCoreSec`. -/
instance instLieRingCoreSections {L : LAGroupoid R M E V secE secV} : LieRing L.coreSections where
  add_lie c₁ c₂ c₃ := L.rCoreSec_injective (by
    rw [L.rCoreSec_lie, L.rCoreSec_add, L.rCoreSec_add, L.rCoreSec_lie, L.rCoreSec_lie, add_lie])
  lie_add c₁ c₂ c₃ := L.rCoreSec_injective (by
    rw [L.rCoreSec_lie, L.rCoreSec_add, L.rCoreSec_add, L.rCoreSec_lie, L.rCoreSec_lie, lie_add])
  lie_self c := L.rCoreSec_injective (by rw [L.rCoreSec_lie, lie_self, L.rCoreSec_zero])
  leibniz_lie c₁ c₂ c₃ := L.rCoreSec_injective (by
    rw [L.rCoreSec_lie, L.rCoreSec_lie, L.rCoreSec_add, L.rCoreSec_lie, L.rCoreSec_lie,
      L.rCoreSec_lie, L.rCoreSec_lie, leibniz_lie])

/-- `LieAlgebra R` structure on `L.coreSections` induced from `L.ArrowSections` via `rCoreSec`. -/
instance instLieAlgebraCoreSections {L : LAGroupoid R M E V secE secV} :
    LieAlgebra R L.coreSections where
  lie_smul r c₁ c₂ := L.rCoreSec_injective (by
    rw [L.rCoreSec_lie, L.rCoreSec_smul, L.rCoreSec_smul, L.rCoreSec_lie, lie_smul])

/-- Right core translation as an injective Lie algebra homomorphism
`L.coreSections →ₗ⁅R⁆ L.ArrowSections`. -/
def rCoreSectionLieHom : L.coreSections →ₗ⁅R⁆ L.ArrowSections where
  toFun := L.rCoreSec
  map_add' := L.rCoreSec_add
  map_smul' := L.rCoreSec_smul
  map_lie' {c₁ c₂} := L.rCoreSec_lie c₁ c₂

/-- Pointwise evaluation of `L.rCoreSectionLieHom`. -/
@[simp] theorem rCoreSectionLieHom_apply (c : L.coreSections) {x y : M} (g : x ⟶ y) :
    L.arrowFun (L.rCoreSectionLieHom c) x y g = L.rCoreTrans g (c.1 y) := rfl

/-- Left-invariant and right-invariant core sections commute in `L.ArrowSections`. -/
theorem lie_lCoreSection_rCoreSection (c₁ c₂ : L.coreSections) :
    ⁅L.lCoreSec c₁, L.rCoreSec c₂⁆ = 0 := by
  have h : L.IsMulRelated
      (L.bracketV (L.lCoreSec c₁).val 0).1
      (L.bracketV 0 (L.rCoreSec c₂).val).1
      (L.bracketV (L.lCoreSec c₁).val (L.rCoreSec c₂).val).1 :=
    L.mul_related_lie (u₁ := (L.lCoreSec c₁).val) (v₁ := 0) (w₁ := (L.lCoreSec c₁).val)
      (u₂ := 0) (v₂ := (L.rCoreSec c₂).val) (w₂ := (L.rCoreSec c₂).val)
      (L.isMulRelated_lCoreSection_zero c₁.1) (L.isMulRelated_zero_rCoreSection c₂.1)
  have h1 : (L.bracketV (L.lCoreSec c₁).val 0).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  have h2 : (L.bracketV 0 (L.rCoreSec c₂).val).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  rw [h1, h2] at h
  exact L.arrowSections_ext (by funext x y g; exact L.eq_zero_of_isMulRelated_zero_zero h g)

/-- Left core translation is a Lie anti-homomorphism: `⁅c₁^l, c₂^l⁆ = -⁅c₁, c₂⁆^l`. -/
theorem lCoreSection_lie (c₁ c₂ : L.coreSections) :
    ⁅L.lCoreSec c₁, L.lCoreSec c₂⁆ = -L.lCoreSec ⁅c₁, c₂⁆ := by
  have h : L.IsMulRelated
      (L.bracketV (L.rCoreSec c₁).val (L.rCoreSec c₂).val).1
      (L.bracketV (-(L.lCoreSec c₁).val) (-(L.lCoreSec c₂).val)).1
      (L.bracketV 0 0).1 :=
    L.mul_related_lie (u₁ := (L.rCoreSec c₁).val) (v₁ := -(L.lCoreSec c₁).val) (w₁ := 0)
      (u₂ := (L.rCoreSec c₂).val) (v₂ := -(L.lCoreSec c₂).val) (w₂ := 0)
      (L.isMulRelated_rCoreSection_neg_lCoreSection c₁.1)
      (L.isMulRelated_rCoreSection_neg_lCoreSection c₂.1)
  have h1 : (L.bracketV (L.rCoreSec c₁).val (L.rCoreSec c₂).val).1 = L.rCoreSection ⁅c₁, c₂⁆.1 :=
    congrArg L.arrowFun (L.rCoreSec_lie c₁ c₂).symm
  have h2 : (L.bracketV (-(L.lCoreSec c₁).val) (-(L.lCoreSec c₂).val)).1 =
      L.arrowFun ⁅L.lCoreSec c₁, L.lCoreSec c₂⁆ := by
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]; rfl
  have h3 : (L.bracketV 0 0).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  rw [h1, h2, h3] at h
  exact L.arrowSections_ext (by
    funext x y g
    exact L.eq_of_isMulRelated_left h (L.isMulRelated_rCoreSection_neg_lCoreSection ⁅c₁, c₂⁆.1) g)

/-- The core-anchor map induces a Lie algebra homomorphism `L.coreSections →ₗ⁅R⁆ L.BaseSections`. -/
def coreAnchorLieHom : L.coreSections →ₗ⁅R⁆ L.BaseSections where
  toFun c := ⟨⟨fun x ↦ L.coreAnchor x (c.1 x), by
    have h := L.tgt_id_mem_secE c.2
    convert h using 1; funext x; simp⟩⟩
  map_add' _ _ := L.baseSections_ext (funext fun x ↦ map_add (L.coreAnchor x) _ _)
  map_smul' r _ := L.baseSections_ext (funext fun x ↦ map_smul (L.coreAnchor x) r _)
  map_lie' {c₁ c₂} := L.baseSections_ext (funext fun x ↦ by
    have h := L.tgt_related_lie (u₁ := (L.rCoreSec c₁).val) (u₂ := (L.rCoreSec c₂).val)
      (X₁ := ⟨fun y ↦ L.coreAnchor y (c₁.1 y), by
        convert L.tgt_id_mem_secE c₁.2 using 1; funext y; simp⟩)
      (X₂ := ⟨fun y ↦ L.coreAnchor y (c₂.1 y), by
        convert L.tgt_id_mem_secE c₂.2 using 1; funext y; simp⟩)
      (L.isTgtRelated_rCoreSection c₁.1) (L.isTgtRelated_rCoreSection c₂.1) (𝟙 x)
    have hlie : (L.bracketV (L.rCoreSec c₁).val (L.rCoreSec c₂).val).1 =
        L.rCoreSection ⁅c₁, c₂⁆.1 :=
      congrArg L.arrowFun (L.rCoreSec_lie c₁ c₂).symm
    rw [hlie] at h
    rw [L.baseFun_lie, L.baseFun_mk]
    simpa using h)

/-- Pointwise evaluation of `L.coreAnchorLieHom`. -/
@[simp] theorem coreAnchorLieHom_apply (c : L.coreSections) (x : M) :
    L.baseFun (L.coreAnchorLieHom c) x = L.coreAnchor x (c.1 x) := rfl

/-- The core differential `c ↦ c^r - c^l` as a Lie algebra homomorphism
`L.coreSections →ₗ⁅R⁆ L.multSections`. -/
def coreDiffLieHom : L.coreSections →ₗ⁅R⁆ L.multSections where
  toFun c := ⟨L.rCoreSec c - L.lCoreSec c,
    ⟨L.coreAnchorLieHom c,
     fun g ↦ by change L.src g (L.rCoreTrans g (c.1 _) - L.lCoreTrans g (c.1 _)) = _; simp,
     fun g ↦ by change L.tgt g (L.rCoreTrans g (c.1 _) - L.lCoreTrans g (c.1 _)) = _; simp,
     fun g h ↦ ⟨by
        change L.tgt g (L.rCoreTrans g (c.1 _) - L.lCoreTrans g (c.1 _)) =
          L.src h (L.rCoreTrans h (c.1 _) - L.lCoreTrans h (c.1 _))
        simp,
      ((L.coreDiff c.1).comp_eq g h).symm⟩⟩⟩
  map_add' c₁ c₂ := Subtype.ext (L.arrowSections_ext (by
    funext x y g
    change L.rCoreTrans g (c₁.1 y + c₂.1 y) - L.lCoreTrans g (c₁.1 x + c₂.1 x) =
      (L.rCoreTrans g (c₁.1 y) - L.lCoreTrans g (c₁.1 x)) +
        (L.rCoreTrans g (c₂.1 y) - L.lCoreTrans g (c₂.1 x))
    rw [map_add, map_add]; abel))
  map_smul' r c := Subtype.ext (L.arrowSections_ext (by
    funext x y g
    change L.rCoreTrans g (r • c.1 y) - L.lCoreTrans g (r • c.1 x) =
      r • (L.rCoreTrans g (c.1 y) - L.lCoreTrans g (c.1 x))
    rw [map_smul, map_smul, smul_sub]))
  map_lie' {c₁ c₂} := by
    apply Subtype.ext
    change L.rCoreSec ⁅c₁, c₂⁆ - L.lCoreSec ⁅c₁, c₂⁆ =
      ⁅L.rCoreSec c₁ - L.lCoreSec c₁, L.rCoreSec c₂ - L.lCoreSec c₂⁆
    have h12 : ⁅L.rCoreSec c₁, L.lCoreSec c₂⁆ = 0 := by
      rw [← lie_skew, L.lie_lCoreSection_rCoreSection c₂ c₁, neg_zero]
    rw [sub_lie, lie_sub, lie_sub, L.rCoreSec_lie, L.lCoreSection_lie,
      L.lie_lCoreSection_rCoreSection, h12]
    abel

/-- Pointwise evaluation of `L.coreDiffLieHom`. -/
@[simp] theorem coreDiffLieHom_apply (c : L.coreSections) {x y : M} (g : x ⟶ y) :
    L.arrowFun (L.coreDiffLieHom c).1 x y g = L.rCoreTrans g (c.1 y) - L.lCoreTrans g (c.1 x) := rfl

/-- The base section covered by `coreDiffLieHom c` is `coreAnchorLieHom c`. -/
theorem multBaseHom_coreDiffLieHom (c : L.coreSections) :
    L.multBaseHom (L.coreDiffLieHom c) = L.coreAnchorLieHom c := by
  apply L.baseSections_ext; funext x
  change L.src (𝟙 x) (L.rCoreTrans (𝟙 x) (c.1 x) - L.lCoreTrans (𝟙 x) (c.1 x)) = _
  simp

/-- The bracket of a multiplicative section with a right-invariant core section is
multiplication-related to `0` on the left. -/
theorem isMulRelated_zero_lie_mult (ξ : L.multSections) (c : L.coreSections) :
    L.IsMulRelated 0 (L.arrowFun ⁅ξ.1, L.rCoreSec c⁆) (L.arrowFun ⁅ξ.1, L.rCoreSec c⁆) := by
  have h : L.IsMulRelated
      (L.bracketV ξ.1.val 0).1
      (L.bracketV ξ.1.val (L.rCoreSec c).val).1
      (L.bracketV ξ.1.val (L.rCoreSec c).val).1 :=
    L.mul_related_lie (u₁ := ξ.1.val) (v₁ := ξ.1.val) (w₁ := ξ.1.val)
      (u₂ := 0) (v₂ := (L.rCoreSec c).val) (w₂ := (L.rCoreSec c).val)
      (L.multSections_isMulRelated ξ) (L.isMulRelated_zero_rCoreSection c.1)
  have h0 : (L.bracketV ξ.1.val 0).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  rw [h0] at h
  rw [L.arrowFun_lie]
  intro x y z g h'
  exact h g h'

/-- Action of a multiplicative section `ξ` on a core section `c`, characterized by
`(multAct ξ c)^r = ⁅ξ, c^r⁆`. -/
def multAct (ξ : L.multSections) (c : L.coreSections) : L.coreSections :=
  let hmul : L.IsMulRelated 0 (L.arrowFun ⁅ξ.1, L.rCoreSec c⁆)
      (L.arrowFun ⁅ξ.1, L.rCoreSec c⁆) :=
    L.isMulRelated_zero_lie_mult ξ c
  ⟨fun x ↦ ⟨L.arrowFun ⁅ξ.1, L.rCoreSec c⁆ x x (𝟙 x), by
      obtain ⟨h0, _⟩ := hmul (𝟙 x) (𝟙 x); simpa using h0.symm⟩,
   by
    obtain ⟨c', hc'⟩ := L.exists_coreSection_of_isMulRelated_zero_left hmul
    have hce : c'.1 = fun x ↦ ⟨L.arrowFun ⁅ξ.1, L.rCoreSec c⁆ x x (𝟙 x), by
        obtain ⟨h0, _⟩ := hmul (𝟙 x) (𝟙 x); simpa using h0.symm⟩ := by
      funext x; apply Subtype.ext
      have hx := congrFun (congrFun (congrFun (congrArg L.arrowFun hc') x) x) (𝟙 x)
      rw [L.rCoreSec_apply, L.rCoreTrans_id] at hx
      exact hx
    change L.rCoreSection _ ∈ secV
    rw [← hce]; exact c'.2⟩

/-- Right core translation characterizes `L.multAct`: `(multAct ξ c)^r = ⁅ξ, c^r⁆`. -/
theorem rCoreSec_multAct (ξ : L.multSections) (c : L.coreSections) :
    L.rCoreSec (L.multAct ξ c) = ⁅ξ.1, L.rCoreSec c⁆ := by
  obtain ⟨c', hc'⟩ := L.exists_coreSection_of_isMulRelated_zero_left
    (L.isMulRelated_zero_lie_mult ξ c)
  have hce : c' = L.multAct ξ c := by
    apply Subtype.ext; funext x; apply Subtype.ext
    have hx := congrFun (congrFun (congrFun (congrArg L.arrowFun hc') x) x) (𝟙 x)
    rw [L.rCoreSec_apply, L.rCoreTrans_id] at hx
    exact hx
  rw [← hce, hc']

/-- Left core translation is also equivariant for `L.multAct`: `(multAct ξ c)^l = ⁅ξ, c^l⁆`. -/
theorem lCoreSec_multAct (ξ : L.multSections) (c : L.coreSections) :
    L.lCoreSec (L.multAct ξ c) = ⁅ξ.1, L.lCoreSec c⁆ := by
  have h : L.IsMulRelated
      (L.bracketV ξ.1.val (L.rCoreSec c).val).1
      (L.bracketV ξ.1.val (-(L.lCoreSec c).val)).1
      (L.bracketV ξ.1.val 0).1 :=
    L.mul_related_lie (u₁ := ξ.1.val) (v₁ := ξ.1.val) (w₁ := ξ.1.val)
      (u₂ := (L.rCoreSec c).val) (v₂ := -(L.lCoreSec c).val) (w₂ := 0)
      (L.multSections_isMulRelated ξ) (L.isMulRelated_rCoreSection_neg_lCoreSection c.1)
  have h1 : (L.bracketV ξ.1.val (L.rCoreSec c).val).1 = L.rCoreSection (L.multAct ξ c).1 :=
    congrArg L.arrowFun (L.rCoreSec_multAct ξ c).symm
  have h2 : (L.bracketV ξ.1.val (-(L.lCoreSec c).val)).1 =
      L.arrowFun (-⁅ξ.1, L.lCoreSec c⁆) := by
    rw [map_neg]; rfl
  have h3 : (L.bracketV ξ.1.val 0).1 = (0 : ∀ (x y : M) (g : x ⟶ y), V g) := by simp
  rw [h1, h2, h3] at h
  have hneg : (-⁅ξ.1, L.lCoreSec c⁆ : L.ArrowSections) = -L.lCoreSec (L.multAct ξ c) :=
    L.arrowSections_ext (by
      funext x y g
      exact L.eq_of_isMulRelated_left h
        (L.isMulRelated_rCoreSection_neg_lCoreSection (L.multAct ξ c).1) g)
  exact (neg_inj.mp hneg).symm

/-- Derivation action `L.multSections →ₗ⁅R⁆ LieDerivation R L.coreSections L.coreSections` of
multiplicative sections on core sections. -/
def multActCore : L.multSections →ₗ⁅R⁆ LieDerivation R L.coreSections L.coreSections where
  toFun ξ :=
    { toFun := L.multAct ξ
      map_add' c₁ c₂ := L.rCoreSec_injective (by
        rw [L.rCoreSec_multAct, L.rCoreSec_add, L.rCoreSec_add, lie_add,
          L.rCoreSec_multAct, L.rCoreSec_multAct])
      map_smul' r c := L.rCoreSec_injective (by
        rw [L.rCoreSec_multAct, L.rCoreSec_smul, L.rCoreSec_smul, lie_smul,
          L.rCoreSec_multAct]; rfl)
      leibniz' c₁ c₂ := L.rCoreSec_injective (by
        change L.rCoreSec (L.multAct ξ ⁅c₁, c₂⁆) =
          L.rCoreSec (⁅c₁, L.multAct ξ c₂⁆ - ⁅c₂, L.multAct ξ c₁⁆)
        rw [L.rCoreSec_multAct, L.rCoreSec_lie, leibniz_lie, L.rCoreSec_sub, L.rCoreSec_lie,
          L.rCoreSec_lie, L.rCoreSec_multAct, L.rCoreSec_multAct, ← lie_skew (L.rCoreSec c₂),
          sub_neg_eq_add, add_comm]) }
  map_add' ξ₁ ξ₂ := LieDerivation.ext fun c ↦ L.rCoreSec_injective (by
    change L.rCoreSec (L.multAct (ξ₁ + ξ₂) c) =
      L.rCoreSec (L.multAct ξ₁ c + L.multAct ξ₂ c)
    rw [L.rCoreSec_multAct, L.rCoreSec_add, L.rCoreSec_multAct, L.rCoreSec_multAct]
    exact add_lie ξ₁.1 ξ₂.1 (L.rCoreSec c))
  map_smul' r ξ := LieDerivation.ext fun c ↦ L.rCoreSec_injective (by
    change L.rCoreSec (L.multAct (r • ξ) c) = L.rCoreSec (r • L.multAct ξ c)
    rw [L.rCoreSec_multAct, L.rCoreSec_smul, L.rCoreSec_multAct]
    exact smul_lie r ξ.1 (L.rCoreSec c))
  map_lie' {ξ₁ ξ₂} := LieDerivation.ext fun c ↦ L.rCoreSec_injective (by
    change L.rCoreSec (L.multAct ⁅ξ₁, ξ₂⁆ c) =
      L.rCoreSec (L.multAct ξ₁ (L.multAct ξ₂ c) - L.multAct ξ₂ (L.multAct ξ₁ c))
    rw [L.rCoreSec_sub, L.rCoreSec_multAct, L.rCoreSec_multAct, L.rCoreSec_multAct,
      L.rCoreSec_multAct, L.rCoreSec_multAct, LieSubalgebra.coe_bracket, lie_lie])

/-- Right core translation characterizes `L.multActCore`: `(ξ · c)^r = ⁅ξ, c^r⁆`. -/
theorem rCoreSectionLieHom_multActCore (ξ : L.multSections) (c : L.coreSections) :
    L.rCoreSectionLieHom (L.multActCore ξ c) = ⁅ξ.1, L.rCoreSectionLieHom c⁆ :=
  L.rCoreSec_multAct ξ c

/-- The Ortiz–Waldron crossed module of multiplicative sections
`L.coreSections → L.multSections` of an $\mathcal{LA}$-groupoid. -/
def crossedModule : LieAlgebra.CrossedModule R L.coreSections L.multSections where
  bdry := L.coreDiffLieHom
  act := L.multActCore
  bdry_act ξ c := by
    apply Subtype.ext
    change L.rCoreSec (L.multAct ξ c) - L.lCoreSec (L.multAct ξ c) =
      ⁅ξ.1, L.rCoreSec c - L.lCoreSec c⁆
    rw [L.rCoreSec_multAct, L.lCoreSec_multAct, lie_sub]
  act_bdry c₁ c₂ := L.rCoreSec_injective (by
    change L.rCoreSec (L.multAct (L.coreDiffLieHom c₁) c₂) = L.rCoreSec ⁅c₁, c₂⁆
    rw [L.rCoreSec_multAct, L.rCoreSec_lie]
    change ⁅L.rCoreSec c₁ - L.lCoreSec c₁, L.rCoreSec c₂⁆ = ⁅L.rCoreSec c₁, L.rCoreSec c₂⁆
    rw [sub_lie, L.lie_lCoreSection_rCoreSection, sub_zero])

/-- The boundary map of `L.crossedModule` is `L.coreDiffLieHom`. -/
@[simp] theorem crossedModule_bdry : L.crossedModule.bdry = L.coreDiffLieHom := rfl

/-- The action of `L.crossedModule` is `L.multActCore`. -/
@[simp] theorem crossedModule_act : L.crossedModule.act = L.multActCore := rfl

end CrossedModule

end LAGroupoid
