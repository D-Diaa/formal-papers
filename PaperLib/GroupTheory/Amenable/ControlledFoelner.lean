module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import TauCeti.GroupTheory.Amenable.Foelner
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Controlled Følner Sequences, Cayley Word Diameter, and Growth-Følner Bounds

Right and left Følner boundaries, left- and right-invariant Cayley word diameters, symmetric
difference estimates along Cayley generators, and controlled Følner sequences in finitely generated
amenable groups, following Tessera (*Vanishing of the first reduced cohomology with values in an
$L^p$-representation*, Ann. Inst. Fourier 59 (2009)) and Cornulier--Tessera (*On the vanishing of
reduced $1$-cohomology for Banach representations*, Ann. Inst. Fourier 70 (2020)).

## Main declarations

* `Group.wordDiam`, `Group.cayleyRightWordDist`, `Group.rightWordDiam`, `Group.wordDiam_inv`.
* `Group.folnerRightBoundary`, `Group.folnerRightBoundaryFinset`, `Group.folnerLeftBoundary`,
  `Group.folnerRightBoundary_inv`, `Group.card_mul_singleton_symmDiff_le`,
  `Group.card_mul_singleton_symmDiff_le_mul_wordLength`, `Group.invLeftTranslate`,
  `Group.cayleyWordLength_le_wordDiam_of_mem_invLeftTranslate`,
  `Group.card_smul_symmDiff_invLeftTranslate_le`.
* `Group.IsRightBoundaryFoelnerSeq`, `Group.IsLeftBoundaryFoelnerSeq`,
  `Group.isLeftBoundaryFoelnerSeq_inv_iff`,
  `Group.isRightBoundaryFoelnerSeq_iff_forall_tendsto_symmDiff`,
  `Group.IsRightBoundaryFoelnerSeq.hasFoelnerSets`, `Group.IsRightBoundaryFoelnerSeq.amenable`,
  `Group.IsControlledRightFoelnerSeq`, `Group.IsControlledLeftFoelnerSeq`,
  `Group.isControlledLeftFoelnerSeq_inv_iff`, `Group.HasControlledFoelnerSeq`,
  `Group.HasControlledFoelnerSeq.fg`, `Group.HasControlledFoelnerSeq.hasFoelnerSets`,
  `Group.HasControlledFoelnerSeq.amenable`, `Group.hasControlledFoelnerSeq_iff_left`.
* `Group.exists_wordLength_eq_of_infinite`,
  `Group.folnerRightBoundary_nonempty_of_infinite`,
  `Group.IsRightBoundaryFoelnerSeq.folnerRightBoundary_nonempty_of_infinite`,
  `Group.IsRightBoundaryFoelnerSeq.tendsto_card_atTop_of_infinite`,
  `Group.IsRightBoundaryFoelnerSeq.tendsto_wordDiam_atTop_of_infinite`,
  `Group.IsControlledRightFoelnerSeq.wordDiam_pos_of_infinite`,
  `Group.card_le_cayleyGrowth_wordDiam`, `Group.cayleyGrowth_le_ncard_pow`,
  `Group.card_le_exp_wordDiam`, `Group.cayleyWordLength_insert_one`,
  `Group.cayleyWordLength_eq_wordLength_of_inv_eq`, `Group.cayleyWordDist_insert_one`,
  `Group.wordDiam_insert_one`, `Group.folnerRightBoundary_insert_one`,
  `Group.folnerLeftBoundary_insert_one`, `Group.isFiniteSymmGenSet_insert_one`,
  `Group.isRightBoundaryFoelnerSeq_insert_one`, `Group.isControlledRightFoelnerSeq_insert_one`,
  `Group.hasControlledFoelnerSeq_iff_isSymmetricGeneratingSet`,
  `Group.card_le_exp_wordDiam_of_isSymmetricGeneratingSet`.
* `Group.hasControlledFoelnerSeq_multiplicative_int`,
  `Group.not_hasControlledFoelnerSeq_freeGroup`,
  `Group.not_hasControlledFoelnerSeq_freeGroup_fin2`.
-/

public section

open Filter Set
open scoped Pointwise symmDiff Topology

namespace Group

section WordDiameter

variable {G : Type*} [Group G]

/-- Left-invariant Cayley word diameter $\mathrm{diam}_S(F) = \sup_{x, y \in F} d_S(x, y)$
of a finite subset $F \subseteq G$ with respect to $S \subseteq G$ (`0` when $F = \emptyset$). -/
noncomputable def wordDiam (S : Set G) (F : Finset G) : ℕ :=
  sSup {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyWordDist S x y}

/-- Unfolding identity for `Group.wordDiam`. -/
theorem wordDiam_def (S : Set G) (F : Finset G) :
    wordDiam S F = sSup {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyWordDist S x y} := (rfl)

private lemma bddAbove_wordDist_set (S : Set G) (F : Finset G) :
    BddAbove {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyWordDist S x y} :=
  ⟨F.sup fun x ↦ F.sup fun y ↦ cayleyWordDist S x y, by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (Finset.le_sup (f := fun y ↦ cayleyWordDist S x y) hy).trans
      (Finset.le_sup (f := fun x ↦ F.sup fun y ↦ cayleyWordDist S x y) hx)⟩

/-- Every pair $x, y \in F$ satisfies $d_S(x, y) \le \mathrm{diam}_S(F)$. -/
theorem le_wordDiam_of_mem {S : Set G} {F : Finset G} {x y : G} (hx : x ∈ F) (hy : y ∈ F) :
    cayleyWordDist S x y ≤ wordDiam S F := by
  rw [wordDiam_def]
  exact le_csSup (bddAbove_wordDist_set S F) ⟨x, hx, y, hy, rfl⟩

/-- Upper-bound characterization of `Group.wordDiam` for nonempty `F`. -/
theorem wordDiam_le_iff {S : Set G} {F : Finset G} (hF : F.Nonempty) {d : ℕ} :
    wordDiam S F ≤ d ↔ ∀ x ∈ F, ∀ y ∈ F, cayleyWordDist S x y ≤ d := by
  obtain ⟨x₀, hx₀⟩ := hF
  have hne : {k : ℕ | ∃ x ∈ F, ∃ y ∈ F, k = cayleyWordDist S x y}.Nonempty :=
    ⟨cayleyWordDist S x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩
  rw [wordDiam_def, csSup_le_iff (bddAbove_wordDist_set S F) hne]
  exact ⟨fun h x hx y hy ↦ h _ ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, heq⟩ ↦ heq ▸ h x hx y hy⟩

/-- The Cayley word diameter of the empty finset is `0`. -/
@[simp, grind =] theorem wordDiam_empty (S : Set G) : wordDiam S ∅ = 0 := by
  rw [wordDiam_def]
  have hempty : {d : ℕ | ∃ x ∈ (∅ : Finset G), ∃ y ∈ (∅ : Finset G), d = cayleyWordDist S x y} =
      ∅ := by
    ext d; simp
  rw [hempty, csSup_empty]
  rfl

/-- Every singleton finset has Cayley word diameter `0`. -/
@[simp, grind =] theorem wordDiam_singleton (S : Set G) (x : G) : wordDiam S {x} = 0 := by
  refine Nat.le_zero.mp ((wordDiam_le_iff (Finset.singleton_nonempty x)).mpr ?_)
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, cayleyWordDist_self]

/-- Left translation preserves `Group.wordDiam`. -/
theorem wordDiam_left_smul [DecidableEq G] (S : Set G) (g : G) (F : Finset G) :
    wordDiam S (g • F) = wordDiam S F := by
  rw [wordDiam_def, wordDiam_def]
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_smul_finset, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, cayleyWordDist_mul_left S g x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨g * x, ⟨x, hx, rfl⟩, g * y, ⟨y, hy, rfl⟩, (cayleyWordDist_mul_left S g x y).symm⟩

/-- Monotonicity of `Group.wordDiam` under finset inclusion. -/
theorem wordDiam_mono (S : Set G) {F₁ F₂ : Finset G} (hsub : F₁ ⊆ F₂) :
    wordDiam S F₁ ≤ wordDiam S F₂ := by
  rcases F₁.eq_empty_or_nonempty with rfl | hF₁
  · simp
  · exact (wordDiam_le_iff hF₁).mpr fun x hx y hy ↦
      le_wordDiam_of_mem (hsub hx) (hsub hy)

/-- Right-invariant Cayley word distance $d_S^R(x, y) = \ell_S(x y^{-1})$ on $G$. -/
noncomputable def cayleyRightWordDist (S : Set G) (x y : G) : ℕ :=
  cayleyWordLength S (x * y⁻¹)

/-- Unfolding identity for `Group.cayleyRightWordDist`. -/
theorem cayleyRightWordDist_def (S : Set G) (x y : G) :
    cayleyRightWordDist S x y = cayleyWordLength S (x * y⁻¹) := (rfl)

/-- The right-invariant Cayley word distance from an element to itself is `0`. -/
@[simp, grind =] theorem cayleyRightWordDist_self (S : Set G) (x : G) :
    cayleyRightWordDist S x x = 0 := by
  rw [cayleyRightWordDist_def, mul_inv_cancel, cayleyWordLength_one]

/-- Right-translation invariance $d_S^R(x a, y a) = d_S^R(x, y)$. -/
theorem cayleyRightWordDist_mul_right (S : Set G) (x y a : G) :
    cayleyRightWordDist S (x * a) (y * a) = cayleyRightWordDist S x y := by
  rw [cayleyRightWordDist_def, cayleyRightWordDist_def]
  have heq : (x * a) * (y * a)⁻¹ = x * y⁻¹ := by group
  rw [heq]

/-- Relating `cayleyWordDist` on inverses to `cayleyRightWordDist`. -/
theorem cayleyWordDist_inv_inv (S : Set G) (x y : G) :
    cayleyWordDist S x⁻¹ y⁻¹ = cayleyRightWordDist S x y := by
  rw [cayleyWordDist_def, inv_inv, cayleyRightWordDist_def]

/-- Relating `cayleyRightWordDist` on inverses to `cayleyWordDist`. -/
theorem cayleyRightWordDist_inv_inv (S : Set G) (x y : G) :
    cayleyRightWordDist S x⁻¹ y⁻¹ = cayleyWordDist S x y := by
  rw [cayleyRightWordDist_def, inv_inv, cayleyWordDist_def]

/-- Right-invariant Cayley word diameter $\mathrm{diam}_S^R(F) = \sup_{x, y \in F} d_S^R(x, y)$
of a finite subset $F \subseteq G$ (`0` when $F = \emptyset$). -/
noncomputable def rightWordDiam (S : Set G) (F : Finset G) : ℕ :=
  sSup {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyRightWordDist S x y}

/-- Unfolding identity for `Group.rightWordDiam`. -/
theorem rightWordDiam_def (S : Set G) (F : Finset G) :
    rightWordDiam S F = sSup {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyRightWordDist S x y} := (rfl)

private lemma bddAbove_rightWordDist_set (S : Set G) (F : Finset G) :
    BddAbove {d : ℕ | ∃ x ∈ F, ∃ y ∈ F, d = cayleyRightWordDist S x y} :=
  ⟨F.sup fun x ↦ F.sup fun y ↦ cayleyRightWordDist S x y, by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (Finset.le_sup (f := fun y ↦ cayleyRightWordDist S x y) hy).trans
      (Finset.le_sup (f := fun x ↦ F.sup fun y ↦ cayleyRightWordDist S x y) hx)⟩

/-- Every pair $x, y \in F$ satisfies $d_S^R(x, y) \le \mathrm{diam}_S^R(F)$. -/
theorem le_rightWordDiam_of_mem {S : Set G} {F : Finset G} {x y : G} (hx : x ∈ F) (hy : y ∈ F) :
    cayleyRightWordDist S x y ≤ rightWordDiam S F := by
  rw [rightWordDiam_def]
  exact le_csSup (bddAbove_rightWordDist_set S F) ⟨x, hx, y, hy, rfl⟩

/-- Upper-bound characterization of `Group.rightWordDiam` for nonempty `F`. -/
theorem rightWordDiam_le_iff {S : Set G} {F : Finset G} (hF : F.Nonempty) {d : ℕ} :
    rightWordDiam S F ≤ d ↔ ∀ x ∈ F, ∀ y ∈ F, cayleyRightWordDist S x y ≤ d := by
  obtain ⟨x₀, hx₀⟩ := hF
  have hne : {k : ℕ | ∃ x ∈ F, ∃ y ∈ F, k = cayleyRightWordDist S x y}.Nonempty :=
    ⟨cayleyRightWordDist S x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩
  rw [rightWordDiam_def, csSup_le_iff (bddAbove_rightWordDist_set S F) hne]
  exact ⟨fun h x hx y hy ↦ h _ ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, heq⟩ ↦ heq ▸ h x hx y hy⟩

/-- The right-invariant Cayley word diameter of the empty finset is `0`. -/
@[simp, grind =] theorem rightWordDiam_empty (S : Set G) : rightWordDiam S ∅ = 0 := by
  rw [rightWordDiam_def]
  have hempty : {d : ℕ | ∃ x ∈ (∅ : Finset G), ∃ y ∈ (∅ : Finset G),
      d = cayleyRightWordDist S x y} = ∅ := by
    ext d; simp
  rw [hempty, csSup_empty]
  rfl

/-- Every singleton finset has right-invariant Cayley word diameter `0`. -/
@[simp, grind =] theorem rightWordDiam_singleton (S : Set G) (x : G) :
    rightWordDiam S {x} = 0 := by
  refine Nat.le_zero.mp ((rightWordDiam_le_iff (Finset.singleton_nonempty x)).mpr ?_)
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, cayleyRightWordDist_self]

/-- Inversion exchanges left-invariant and right-invariant word diameters:
`wordDiam S F⁻¹ = rightWordDiam S F`. -/
theorem wordDiam_inv [DecidableEq G] (S : Set G) (F : Finset G) :
    wordDiam S F⁻¹ = rightWordDiam S F := by
  rw [wordDiam_def, rightWordDiam_def]
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_inv]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, cayleyWordDist_inv_inv S x y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x⁻¹, ⟨x, hx, rfl⟩, y⁻¹, ⟨y, hy, rfl⟩, (cayleyWordDist_inv_inv S x y).symm⟩

/-- Inversion exchanges right-invariant and left-invariant word diameters:
`rightWordDiam S F⁻¹ = wordDiam S F`. -/
theorem rightWordDiam_inv [DecidableEq G] (S : Set G) (F : Finset G) :
    rightWordDiam S F⁻¹ = wordDiam S F := by
  rw [← wordDiam_inv, inv_inv]

end WordDiameter

section FolnerBoundaries

variable {G : Type*} [Group G]

/-- Right $S$-boundary $\partial_S^R F = \{x \in F : \exists s \in S,\ x s \notin F\}$ of a finite
subset $F \subseteq G$. -/
def folnerRightBoundary (S : Set G) (F : Finset G) : Set G :=
  {x : G | x ∈ F ∧ ∃ s ∈ S, x * s ∉ F}

/-- Unfolding identity for `Group.folnerRightBoundary`. -/
theorem folnerRightBoundary_def (S : Set G) (F : Finset G) :
    folnerRightBoundary S F = {x : G | x ∈ F ∧ ∃ s ∈ S, x * s ∉ F} := (rfl)

/-- Membership characterization for `Group.folnerRightBoundary`. -/
@[simp, grind =] theorem mem_folnerRightBoundary_iff {S : Set G} {F : Finset G} {x : G} :
    x ∈ folnerRightBoundary S F ↔ x ∈ F ∧ ∃ s ∈ S, x * s ∉ F := by rfl

/-- The right Følner boundary of `F` is contained in `(F : Set G)`. -/
theorem folnerRightBoundary_subset (S : Set G) (F : Finset G) :
    folnerRightBoundary S F ⊆ (F : Set G) := fun _ hx ↦
  (mem_folnerRightBoundary_iff.mp hx).1

/-- The right Følner boundary of any finite set `F` is finite. -/
theorem finite_folnerRightBoundary (S : Set G) (F : Finset G) :
    (folnerRightBoundary S F).Finite :=
  F.finite_toSet.subset (folnerRightBoundary_subset S F)

/-- Cardinality bound $|\partial_S^R F| \le |F|$. -/
theorem folnerRightBoundary_ncard_le_card (S : Set G) (F : Finset G) :
    (folnerRightBoundary S F).ncard ≤ F.card :=
  (Set.ncard_le_ncard (folnerRightBoundary_subset S F) F.finite_toSet).trans_eq
    (Set.ncard_coe_finset F)

/-- Left translation commutes with the right Følner boundary:
`folnerRightBoundary S (g • F) = g • folnerRightBoundary S F`. -/
theorem folnerRightBoundary_left_smul [DecidableEq G] (S : Set G) (g : G) (F : Finset G) :
    folnerRightBoundary S (g • F) = g • folnerRightBoundary S F := by
  ext x
  simp only [mem_folnerRightBoundary_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  have hmem : ∀ y : G, y ∈ g • F ↔ g⁻¹ * y ∈ F := fun y ↦ by
    rw [Finset.mem_smul_finset]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by simpa [← hay] using ha, fun hy ↦ ⟨g⁻¹ * y, hy, by simp⟩⟩
  rw [hmem x]
  simp only [hmem, mul_assoc]

/-- Finite-set version of `Group.folnerRightBoundary S F`. -/
noncomputable def folnerRightBoundaryFinset (S : Set G) (F : Finset G) : Finset G :=
  (finite_folnerRightBoundary S F).toFinset

/-- Unfolding identity for `Group.folnerRightBoundaryFinset`. -/
theorem folnerRightBoundaryFinset_def (S : Set G) (F : Finset G) :
    folnerRightBoundaryFinset S F = (finite_folnerRightBoundary S F).toFinset := (rfl)

/-- Coercion of `Group.folnerRightBoundaryFinset S F` to `Set G` is
`Group.folnerRightBoundary`. -/
@[simp, grind =] theorem coe_folnerRightBoundaryFinset (S : Set G) (F : Finset G) :
    (folnerRightBoundaryFinset S F : Set G) = folnerRightBoundary S F := by
  rw [folnerRightBoundaryFinset_def, (finite_folnerRightBoundary S F).coe_toFinset]

/-- Membership characterization for `Group.folnerRightBoundaryFinset`. -/
@[simp, grind =] theorem mem_folnerRightBoundaryFinset_iff {S : Set G} {F : Finset G} {x : G} :
    x ∈ folnerRightBoundaryFinset S F ↔ x ∈ F ∧ ∃ s ∈ S, x * s ∉ F := by
  rw [← Finset.mem_coe, coe_folnerRightBoundaryFinset, mem_folnerRightBoundary_iff]

/-- Cardinality of `Group.folnerRightBoundaryFinset S F` equals
`(folnerRightBoundary S F).ncard`. -/
@[simp, grind =] theorem card_folnerRightBoundaryFinset (S : Set G) (F : Finset G) :
    (folnerRightBoundaryFinset S F).card = (folnerRightBoundary S F).ncard := by
  rw [← Set.ncard_coe_finset, coe_folnerRightBoundaryFinset]

/-- Decidable `Finset.filter` characterization of `Group.folnerRightBoundaryFinset` for finite
`S : Finset G`. -/
theorem folnerRightBoundaryFinset_coe [DecidableEq G] (S F : Finset G) :
    folnerRightBoundaryFinset (S : Set G) F = F.filter (fun x ↦ ∃ s ∈ S, x * s ∉ F) := by
  ext x
  simp only [mem_folnerRightBoundaryFinset_iff, Finset.mem_filter, Finset.mem_coe]

/-- Left $S$-boundary $\partial_S^L F = \{x \in F : \exists s \in S,\ s x \notin F\}$ of a finite
subset $F \subseteq G$. -/
def folnerLeftBoundary (S : Set G) (F : Finset G) : Set G :=
  {x : G | x ∈ F ∧ ∃ s ∈ S, s * x ∉ F}

/-- Unfolding identity for `Group.folnerLeftBoundary`. -/
theorem folnerLeftBoundary_def (S : Set G) (F : Finset G) :
    folnerLeftBoundary S F = {x : G | x ∈ F ∧ ∃ s ∈ S, s * x ∉ F} := (rfl)

/-- Membership characterization for `Group.folnerLeftBoundary`. -/
@[simp, grind =] theorem mem_folnerLeftBoundary_iff {S : Set G} {F : Finset G} {x : G} :
    x ∈ folnerLeftBoundary S F ↔ x ∈ F ∧ ∃ s ∈ S, s * x ∉ F := by rfl

/-- The left Følner boundary of `F` is contained in `(F : Set G)`. -/
theorem folnerLeftBoundary_subset (S : Set G) (F : Finset G) :
    folnerLeftBoundary S F ⊆ (F : Set G) := fun _ hx ↦
  (mem_folnerLeftBoundary_iff.mp hx).1

/-- The left Følner boundary of any finite set `F` is finite. -/
theorem finite_folnerLeftBoundary (S : Set G) (F : Finset G) :
    (folnerLeftBoundary S F).Finite :=
  F.finite_toSet.subset (folnerLeftBoundary_subset S F)

/-- Cardinality bound $|\partial_S^L F| \le |F|$. -/
theorem folnerLeftBoundary_ncard_le_card (S : Set G) (F : Finset G) :
    (folnerLeftBoundary S F).ncard ≤ F.card :=
  (Set.ncard_le_ncard (folnerLeftBoundary_subset S F) F.finite_toSet).trans_eq
    (Set.ncard_coe_finset F)

/-- For symmetric $S$ ($S^{-1} = S$), inversion maps the left Følner boundary of $F$ onto the
right Følner boundary of $F^{-1}$. -/
theorem folnerRightBoundary_inv [DecidableEq G] {S : Set G} (hinv : S⁻¹ = S) (F : Finset G) :
    folnerRightBoundary S F⁻¹ = (folnerLeftBoundary S F)⁻¹ := by
  ext x
  simp only [mem_folnerRightBoundary_iff, Finset.mem_inv, Set.mem_inv,
    mem_folnerLeftBoundary_iff]
  have hmem : ∀ a : G, (∃ y ∈ F, y⁻¹ = a) ↔ a⁻¹ ∈ F := fun a ↦
    ⟨fun ⟨y, hy, hya⟩ ↦ hya ▸ (inv_inv y).symm ▸ hy, fun ha ↦ ⟨a⁻¹, ha, inv_inv a⟩⟩
  rw [hmem x]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨s, hs, hns⟩
    refine ⟨s⁻¹, hinv ▸ Set.inv_mem_inv.mpr hs, fun hmem_sx ↦ hns ?_⟩
    rw [hmem (x * s), mul_inv_rev]
    exact hmem_sx
  · rintro ⟨t, ht, hnt⟩
    refine ⟨t⁻¹, hinv ▸ Set.inv_mem_inv.mpr ht, fun hmem_xt ↦ hnt ?_⟩
    rw [hmem (x * t⁻¹), mul_inv_rev, inv_inv] at hmem_xt
    exact hmem_xt

/-- For symmetric $S$ ($S^{-1} = S$), $|\partial_S^R (F^{-1})| = |\partial_S^L F|$. -/
theorem ncard_folnerRightBoundary_inv [DecidableEq G] {S : Set G} (hinv : S⁻¹ = S)
    (F : Finset G) : (folnerRightBoundary S F⁻¹).ncard = (folnerLeftBoundary S F).ncard := by
  rw [folnerRightBoundary_inv hinv F, ← Set.image_inv_eq_inv,
    Set.ncard_image_of_injective _ inv_injective]

section SymmDiffEstimates

variable [DecidableEq G]

private lemma mem_mul_singleton_iff (F : Finset G) (g x : G) :
    x ∈ F * {g} ↔ x * g⁻¹ ∈ F := by
  rw [Finset.mem_mul]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by rw [Finset.mem_singleton.mp hb] at hab; simpa [← hab],
    fun hx ↦ ⟨x * g⁻¹, hx, g, Finset.mem_singleton_self g, by simp⟩⟩

private lemma card_mul_singleton (F : Finset G) (g : G) : (F * {g}).card = F.card := by
  refine Finset.card_bij (fun x _ ↦ x * g⁻¹) ?_ ?_ ?_
  · intro x hx; exact (mem_mul_singleton_iff F g x).mp hx
  · intro x _ y _ hxy; exact mul_right_cancel hxy
  · intro a ha; exact ⟨a * g, (mem_mul_singleton_iff F g (a * g)).mpr (by simpa), by simp⟩

private lemma mul_singleton_symmDiff_mul_singleton (A B : Finset G) (g : G) :
    (A * {g}) ∆ (B * {g}) = (A ∆ B) * {g} := by
  ext x
  simp only [Finset.mem_symmDiff, mem_mul_singleton_iff]

private lemma card_mul_singleton_symmDiff_eq_two_mul (F : Finset G) (g : G) :
    ((F * {g}) ∆ F).card = 2 * (F \ (F * {g})).card := by
  have hsdiff : ((F * {g}) \ F).card = (F \ (F * {g})).card := by
    have h1 := Finset.card_sdiff_add_card_inter (F * {g}) F
    have h2 := Finset.card_sdiff_add_card_inter F (F * {g})
    rw [card_mul_singleton, Finset.inter_comm] at h1
    omega
  have hdisj : Disjoint ((F * {g}) \ F) (F \ (F * {g})) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj, hsdiff, two_mul]

/-- Single-generator right symmetric difference bound: for symmetric $S$ and $s \in S$,
$|(F \cdot \{s\}) \triangle F| \le 2 |\partial_S^R F|$. -/
theorem card_mul_singleton_symmDiff_le {S : Set G} (hinv : S⁻¹ = S) (F : Finset G) {s : G}
    (hs : s ∈ S) : ((F * {s}) ∆ F).card ≤ 2 * (folnerRightBoundary S F).ncard := by
  rw [card_mul_singleton_symmDiff_eq_two_mul, ← card_folnerRightBoundaryFinset]
  refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx ↦ ?_)
  rw [Finset.mem_sdiff, mem_mul_singleton_iff] at hx
  exact mem_folnerRightBoundaryFinset_iff.mpr ⟨hx.1, s⁻¹, hinv ▸ Set.inv_mem_inv.mpr hs, hx.2⟩

/-- Word-length right symmetric difference bound: for `IsFiniteSymmGenSet S` and any $g \in G$,
$|(F \cdot \{g\}) \triangle F| \le 2 \ell_S(g) |\partial_S^R F|$. -/
theorem card_mul_singleton_symmDiff_le_mul_wordLength {S : Set G} (hS : IsFiniteSymmGenSet S)
    (F : Finset G) (g : G) :
    ((F * {g}) ∆ F).card ≤ 2 * cayleyWordLength S g * (folnerRightBoundary S F).ncard := by
  have hstep : ∀ n : ℕ, ∀ h ∈ cayleyBall S n,
      ((F * {h}) ∆ F).card ≤ 2 * n * (folnerRightBoundary S F).ncard := by
    intro n
    induction n with
    | zero =>
      intro h hh
      rw [cayleyBall_zero, Set.mem_singleton_iff] at hh
      subst hh
      have hmul : F * {(1 : G)} = F := by ext x; simp [mem_mul_singleton_iff]
      simp [hmul]
    | succ n ih =>
      intro h hh
      rw [cayleyBall_succ] at hh
      obtain ⟨u, hu, s, hs, rfl⟩ := hh
      have hsub : (F * {u * s}) ∆ F ⊆ ((F * {u * s}) ∆ (F * {s})) ∪ ((F * {s}) ∆ F) :=
        fun x hx ↦ Finset.mem_union.mpr (by
          simp only [Finset.mem_symmDiff] at hx ⊢
          tauto)
      have hassoc : F * {u * s} = (F * {u}) * {s} := by
        ext x; simp [mem_mul_singleton_iff, mul_assoc]
      have hcard1 : ((F * {u * s}) ∆ (F * {s})).card = ((F * {u}) ∆ F).card := by
        rw [hassoc, mul_singleton_symmDiff_mul_singleton, card_mul_singleton]
      calc ((F * {u * s}) ∆ F).card
          ≤ (((F * {u * s}) ∆ (F * {s})) ∪ ((F * {s}) ∆ F)).card := Finset.card_le_card hsub
        _ ≤ ((F * {u * s}) ∆ (F * {s})).card + ((F * {s}) ∆ F).card := Finset.card_union_le _ _
        _ = ((F * {u}) ∆ F).card + ((F * {s}) ∆ F).card := by rw [hcard1]
        _ ≤ 2 * n * (folnerRightBoundary S F).ncard + 2 * (folnerRightBoundary S F).ncard :=
            Nat.add_le_add (ih u hu) (card_mul_singleton_symmDiff_le hS.inv_eq_self F hs)
        _ = 2 * (n + 1) * (folnerRightBoundary S F).ncard := by ring
  exact hstep (cayleyWordLength S g) g (hS.mem_cayleyBall_cayleyWordLength g)

/-- Inverted left translate `(h₀⁻¹ • F)⁻¹` turning right Følner sets based at `h₀` into
left Følner sets contained in the word ball of radius `wordDiam S F` (when `h₀ ∈ F`). -/
def invLeftTranslate (h₀ : G) (F : Finset G) : Finset G :=
  (h₀⁻¹ • F)⁻¹

/-- Unfolding identity for `Group.invLeftTranslate`. -/
theorem invLeftTranslate_def (h₀ : G) (F : Finset G) :
    invLeftTranslate h₀ F = (h₀⁻¹ • F)⁻¹ := (rfl)

/-- Membership characterization for `Group.invLeftTranslate`. -/
@[simp, grind =] theorem mem_invLeftTranslate_iff {h₀ : G} {F : Finset G} {u : G} :
    u ∈ invLeftTranslate h₀ F ↔ h₀ * u⁻¹ ∈ F := by
  rw [invLeftTranslate_def, Finset.mem_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_smul_finset] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa [smul_eq_mul, mul_inv_rev] using hz
  · intro hu
    refine ⟨u⁻¹, Finset.mem_smul_finset.mpr ⟨h₀ * u⁻¹, hu, by simp [smul_eq_mul]⟩, inv_inv u⟩

/-- Cardinality of `Group.invLeftTranslate h₀ F` equals `F.card`. -/
@[simp, grind =] theorem card_invLeftTranslate (h₀ : G) (F : Finset G) :
    (invLeftTranslate h₀ F).card = F.card := by
  rw [invLeftTranslate_def]
  have hinv_card : ((h₀⁻¹ • F)⁻¹).card = (h₀⁻¹ • F).card :=
    Finset.card_image_of_injective _ inv_injective
  rw [hinv_card, Finset.card_smul_finset]

/-- Nonemptiness equivalence for `Group.invLeftTranslate`. -/
@[simp] theorem invLeftTranslate_nonempty_iff (h₀ : G) {F : Finset G} :
    (invLeftTranslate h₀ F).Nonempty ↔ F.Nonempty := by
  rw [← Finset.card_pos, card_invLeftTranslate, Finset.card_pos]

/-- `Group.invLeftTranslate h₀ F` is nonempty whenever `F` is nonempty. -/
theorem nonempty_invLeftTranslate (h₀ : G) {F : Finset G} (hF : F.Nonempty) :
    (invLeftTranslate h₀ F).Nonempty :=
  (invLeftTranslate_nonempty_iff h₀).mpr hF

/-- Every element of `Group.invLeftTranslate h₀ F` (for `h₀ ∈ F`) has word length at most
`Group.wordDiam S F`. -/
theorem cayleyWordLength_le_wordDiam_of_mem_invLeftTranslate (S : Set G) {h₀ : G}
    {F : Finset G} (hh₀ : h₀ ∈ F) {u : G} (hu : u ∈ invLeftTranslate h₀ F) :
    cayleyWordLength S u ≤ wordDiam S F := by
  have hu' : h₀ * u⁻¹ ∈ F := mem_invLeftTranslate_iff.mp hu
  have hdist : cayleyWordDist S (h₀ * u⁻¹) h₀ = cayleyWordLength S u := by
    rw [cayleyWordDist_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact hdist ▸ le_wordDiam_of_mem hu' hh₀

/-- Left-action symmetric difference estimate on `Group.invLeftTranslate h₀ F`:
$|(g \cdot ((h_0^{-1} F)^{-1})) \triangle ((h_0^{-1} F)^{-1})| \le 2 \ell_S(g) |\partial_S^R F|$. -/
theorem card_smul_symmDiff_invLeftTranslate_le {S : Set G} (hS : IsFiniteSymmGenSet S)
    (h₀ : G) (F : Finset G) (g : G) :
    ((g • invLeftTranslate h₀ F) ∆ invLeftTranslate h₀ F).card ≤
      2 * cayleyWordLength S g * (folnerRightBoundary S F).ncard := by
  have hsmul : ∀ u : G, u ∈ g • invLeftTranslate h₀ F ↔ h₀ * u⁻¹ * g ∈ F := fun u ↦ by
    rw [Finset.mem_smul_finset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_invLeftTranslate_iff] at hv
      simpa [smul_eq_mul, mul_inv_rev, mul_assoc] using hv
    · intro hu
      refine ⟨g⁻¹ * u, mem_invLeftTranslate_iff.mpr ?_, by simp [smul_eq_mul]⟩
      simpa [mul_inv_rev, mul_assoc] using hu
  have hbij : ((g • invLeftTranslate h₀ F) ∆ invLeftTranslate h₀ F).card =
      ((F * {g⁻¹}) ∆ F).card := by
    refine Finset.card_bij (fun u _ ↦ h₀ * u⁻¹) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_symmDiff, hsmul, mem_invLeftTranslate_iff, mem_mul_singleton_iff,
        inv_inv] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ heq
      exact inv_injective (mul_left_cancel heq)
    · intro z hz
      refine ⟨z⁻¹ * h₀, ?_, by simp⟩
      simp only [Finset.mem_symmDiff, hsmul, mem_invLeftTranslate_iff, mem_mul_singleton_iff,
        inv_inv, mul_inv_rev] at hz ⊢
      simpa [← mul_assoc] using hz
  rw [hbij, ← hS.cayleyWordLength_inv g]
  exact card_mul_singleton_symmDiff_le_mul_wordLength hS F g⁻¹

end SymmDiffEstimates

end FolnerBoundaries

section ControlledFoelnerSequences

variable {G : Type*} [Group G]

/-- A sequence $F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(G)$ is a **right $S$-boundary
Følner sequence** (`Group.IsRightBoundaryFoelnerSeq`) if each $F_n$ is nonempty and
$|\partial_S^R F_n| / |F_n| \to 0$. -/
def IsRightBoundaryFoelnerSeq (S : Set G) (F : ℕ → Finset G) : Prop :=
  (∀ n : ℕ, (F n).Nonempty) ∧
    Tendsto (fun n ↦ ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card) atTop (𝓝 0)

/-- Unfolding identity for `Group.IsRightBoundaryFoelnerSeq`. -/
theorem isRightBoundaryFoelnerSeq_def (S : Set G) (F : ℕ → Finset G) :
    IsRightBoundaryFoelnerSeq S F = ((∀ n : ℕ, (F n).Nonempty) ∧
      Tendsto (fun n ↦ ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card)
        atTop (𝓝 0)) := (rfl)

/-- Characterization of `Group.IsRightBoundaryFoelnerSeq`. -/
@[simp, grind =] theorem isRightBoundaryFoelnerSeq_iff {S : Set G} {F : ℕ → Finset G} :
    IsRightBoundaryFoelnerSeq S F ↔ (∀ n : ℕ, (F n).Nonempty) ∧
      Tendsto (fun n ↦ ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card)
        atTop (𝓝 0) := by rfl

/-- Every set in a right boundary Følner sequence is nonempty. -/
theorem IsRightBoundaryFoelnerSeq.nonempty {S : Set G} {F : ℕ → Finset G}
    (hF : IsRightBoundaryFoelnerSeq S F) (n : ℕ) : (F n).Nonempty :=
  (isRightBoundaryFoelnerSeq_iff.mp hF).1 n

/-- Relative right boundaries of a right boundary Følner sequence tend to `0`. -/
theorem IsRightBoundaryFoelnerSeq.tendsto {S : Set G} {F : ℕ → Finset G}
    (hF : IsRightBoundaryFoelnerSeq S F) :
    Tendsto (fun n ↦ ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0) :=
  (isRightBoundaryFoelnerSeq_iff.mp hF).2

/-- A sequence $F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(G)$ is a **left $S$-boundary
Følner sequence** (`Group.IsLeftBoundaryFoelnerSeq`) if each $F_n$ is nonempty and
$|\partial_S^L F_n| / |F_n| \to 0$. -/
def IsLeftBoundaryFoelnerSeq (S : Set G) (F : ℕ → Finset G) : Prop :=
  (∀ n : ℕ, (F n).Nonempty) ∧
    Tendsto (fun n ↦ ((folnerLeftBoundary S (F n)).ncard : ℝ) / (F n).card) atTop (𝓝 0)

/-- Unfolding identity for `Group.IsLeftBoundaryFoelnerSeq`. -/
theorem isLeftBoundaryFoelnerSeq_def (S : Set G) (F : ℕ → Finset G) :
    IsLeftBoundaryFoelnerSeq S F = ((∀ n : ℕ, (F n).Nonempty) ∧
      Tendsto (fun n ↦ ((folnerLeftBoundary S (F n)).ncard : ℝ) / (F n).card)
        atTop (𝓝 0)) := (rfl)

/-- Characterization of `Group.IsLeftBoundaryFoelnerSeq`. -/
@[simp, grind =] theorem isLeftBoundaryFoelnerSeq_iff {S : Set G} {F : ℕ → Finset G} :
    IsLeftBoundaryFoelnerSeq S F ↔ (∀ n : ℕ, (F n).Nonempty) ∧
      Tendsto (fun n ↦ ((folnerLeftBoundary S (F n)).ncard : ℝ) / (F n).card)
        atTop (𝓝 0) := by rfl

/-- Every set in a left boundary Følner sequence is nonempty. -/
theorem IsLeftBoundaryFoelnerSeq.nonempty {S : Set G} {F : ℕ → Finset G}
    (hF : IsLeftBoundaryFoelnerSeq S F) (n : ℕ) : (F n).Nonempty :=
  (isLeftBoundaryFoelnerSeq_iff.mp hF).1 n

/-- Relative left boundaries of a left boundary Følner sequence tend to `0`. -/
theorem IsLeftBoundaryFoelnerSeq.tendsto {S : Set G} {F : ℕ → Finset G}
    (hF : IsLeftBoundaryFoelnerSeq S F) :
    Tendsto (fun n ↦ ((folnerLeftBoundary S (F n)).ncard : ℝ) / (F n).card)
      atTop (𝓝 0) :=
  (isLeftBoundaryFoelnerSeq_iff.mp hF).2

/-- For symmetric $S$ ($S^{-1} = S$), $F$ is a left $S$-boundary Følner sequence iff
$n \mapsto F_n^{-1}$ is a right $S$-boundary Følner sequence. -/
theorem isLeftBoundaryFoelnerSeq_inv_iff [DecidableEq G] {S : Set G} (hinv : S⁻¹ = S)
    {F : ℕ → Finset G} :
    IsLeftBoundaryFoelnerSeq S F ↔ IsRightBoundaryFoelnerSeq S (fun n ↦ (F n)⁻¹) := by
  simp only [isLeftBoundaryFoelnerSeq_iff, isRightBoundaryFoelnerSeq_iff, Finset.inv_nonempty_iff,
    ncard_folnerRightBoundary_inv hinv]
  refine and_congr_right fun _ ↦ ?_
  have hcard : ∀ n, ((F n)⁻¹).card = (F n).card := fun n ↦
    Finset.card_image_of_injective _ inv_injective
  simp only [hcard]

/-- Equivalence between `Group.IsRightBoundaryFoelnerSeq` and asymptotic right-translation
invariance for every $g \in G$ when `Group.IsFiniteSymmGenSet S`. -/
theorem isRightBoundaryFoelnerSeq_iff_forall_tendsto_symmDiff [DecidableEq G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {F : ℕ → Finset G} :
    IsRightBoundaryFoelnerSeq S F ↔ (∀ n : ℕ, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ (((F n * {g}) ∆ F n).card : ℝ) / (F n).card) atTop (𝓝 0) := by
  refine ⟨fun hF ↦ ⟨hF.nonempty, fun g ↦ ?_⟩, fun ⟨hne, hall⟩ ↦ ⟨hne, ?_⟩⟩
  · refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) (by simpa using hF.tendsto.const_mul (2 * (cayleyWordLength S g : ℝ)))
    have hle : (((F n * {g}) ∆ F n).card : ℝ) ≤
        (2 * (cayleyWordLength S g : ℝ)) * (folnerRightBoundary S (F n)).ncard := by
      exact_mod_cast card_mul_singleton_symmDiff_le_mul_wordLength hS (F n) g
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
  · let S' : Finset G := hS.finite.toFinset
    have hbd_le : ∀ n : ℕ, ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card ≤
        ∑ s ∈ S', (((F n * {s}) ∆ F n).card : ℝ) / (F n).card := fun n ↦ by
      have hsub : folnerRightBoundaryFinset S (F n) ⊆
          S'.biUnion (fun s ↦ (F n).filter (fun x ↦ x * s ∉ F n)) := by
        intro x hx
        obtain ⟨hxF, s, hs, hxs⟩ := mem_folnerRightBoundaryFinset_iff.mp hx
        exact Finset.mem_biUnion.mpr ⟨s, hS.finite.mem_toFinset.mpr hs,
          Finset.mem_filter.mpr ⟨hxF, hxs⟩⟩
      have hstep : ∀ s ∈ S', ((F n).filter (fun x ↦ x * s ∉ F n)).card ≤
          ((F n * {s}) ∆ F n).card := fun s _ ↦ by
        refine Finset.card_le_card_of_injOn (fun x ↦ x * s) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ mul_right_cancel h)
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_symmDiff]
        exact Or.inl ⟨Finset.mem_mul.mpr ⟨x, hx.1, s, Finset.mem_singleton_self s, rfl⟩, hx.2⟩
      have hnat : (folnerRightBoundary S (F n)).ncard ≤
          ∑ s ∈ S', ((F n * {s}) ∆ F n).card := by
        rw [← card_folnerRightBoundaryFinset]
        exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
          (Finset.sum_le_sum hstep))
      have hreal : ((folnerRightBoundary S (F n)).ncard : ℝ) ≤
          ∑ s ∈ S', (((F n * {s}) ∆ F n).card : ℝ) := by exact_mod_cast hnat
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
    have hsum_tend : Tendsto (fun n ↦ ∑ s ∈ S', (((F n * {s}) ∆ F n).card : ℝ) / (F n).card)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum S' fun s _ ↦ hall s
    exact squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hbd_le hsum_tend

/-- Every right $S$-boundary Følner sequence for `IsFiniteSymmGenSet S` yields counting-measure
Følner sets (`TauCeti.HasFoelnerSets G`) via `Group.invLeftTranslate`. -/
theorem IsRightBoundaryFoelnerSeq.hasFoelnerSets {S : Set G} (hS : IsFiniteSymmGenSet S)
    {F : ℕ → Finset G} (hF : IsRightBoundaryFoelnerSeq S F) : TauCeti.HasFoelnerSets G := by
  classical
  refine TauCeti.HasFoelnerSets.of_tendsto_card_smul_symmDiff_div_card (l := atTop)
    (F := fun n ↦ invLeftTranslate 1 (F n))
    (Eventually.of_forall fun n ↦ nonempty_invLeftTranslate 1 (hF.nonempty n)) fun g ↦ ?_
  refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ ?_) (by simpa using hF.tendsto.const_mul (2 * (cayleyWordLength S g : ℝ)))
  rw [card_invLeftTranslate]
  have hle : (((g • invLeftTranslate 1 (F n)) ∆ invLeftTranslate 1 (F n)).card : ℝ) ≤
      (2 * (cayleyWordLength S g : ℝ)) * (folnerRightBoundary S (F n)).ncard := by
    exact_mod_cast card_smul_symmDiff_invLeftTranslate_le hS 1 (F n) g
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Every group admitting a right $S$-boundary Følner sequence for `IsFiniteSymmGenSet S` is
amenable in every topological group topology. -/
theorem IsRightBoundaryFoelnerSeq.amenable {S : Set G} (hS : IsFiniteSymmGenSet S)
    {F : ℕ → Finset G} (hF : IsRightBoundaryFoelnerSeq S F)
    [TopologicalSpace G] [IsTopologicalGroup G] : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets (hF.hasFoelnerSets hS)

/-- A sequence $F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(G)$ is a **controlled right
$S$-Følner sequence** if it is a right $S$-boundary Følner sequence and there exists $C > 0$ such
that for every $n \in \mathbb{N}$, $|\partial_S^R F_n| \cdot \mathrm{diam}_S(F_n) \le C |F_n|$ and
$\mathrm{diam}_S(F_n) = 0 \implies |\partial_S^R F_n| = 0$. -/
def IsControlledRightFoelnerSeq (S : Set G) (F : ℕ → Finset G) : Prop :=
  IsRightBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (wordDiam S (F n) = 0 → (folnerRightBoundary S (F n)).ncard = 0) ∧
    ((folnerRightBoundary S (F n)).ncard : ℝ) * (wordDiam S (F n) : ℝ) ≤ C * (F n).card

/-- Unfolding identity for `Group.IsControlledRightFoelnerSeq`. -/
theorem isControlledRightFoelnerSeq_def (S : Set G) (F : ℕ → Finset G) :
    IsControlledRightFoelnerSeq S F = (IsRightBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (wordDiam S (F n) = 0 → (folnerRightBoundary S (F n)).ncard = 0) ∧
      ((folnerRightBoundary S (F n)).ncard : ℝ) * (wordDiam S (F n) : ℝ) ≤ C * (F n).card) :=
  (rfl)

/-- Characterization of `Group.IsControlledRightFoelnerSeq`. -/
@[simp, grind =] theorem isControlledRightFoelnerSeq_iff {S : Set G} {F : ℕ → Finset G} :
    IsControlledRightFoelnerSeq S F ↔ IsRightBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (wordDiam S (F n) = 0 → (folnerRightBoundary S (F n)).ncard = 0) ∧
      ((folnerRightBoundary S (F n)).ncard : ℝ) * (wordDiam S (F n) : ℝ) ≤ C * (F n).card := by
  rfl

/-- Underlying right boundary Følner sequence of a controlled right Følner sequence. -/
theorem IsControlledRightFoelnerSeq.isRightBoundaryFoelnerSeq {S : Set G} {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S F) : IsRightBoundaryFoelnerSeq S F :=
  (isControlledRightFoelnerSeq_iff.mp hF).1

/-- Nonemptiness of sets in a controlled right Følner sequence. -/
theorem IsControlledRightFoelnerSeq.nonempty {S : Set G} {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S F) (n : ℕ) : (F n).Nonempty :=
  hF.isRightBoundaryFoelnerSeq.nonempty n

/-- Division bound $|\partial_S^R F_n| \le C |F_n| / \mathrm{diam}_S(F_n)$ when
$0 < \mathrm{diam}_S(F_n)$. -/
theorem IsControlledRightFoelnerSeq.exists_ncard_le_div_wordDiam {S : Set G} {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < wordDiam S (F n) →
      ((folnerRightBoundary S (F n)).ncard : ℝ) ≤ C * (F n).card / (wordDiam S (F n) : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := (isControlledRightFoelnerSeq_iff.mp hF).2
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < (wordDiam S (F n) : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ hpos).mpr (hbd n).2

/-- Relative boundary bound $|\partial_S^R F_n| / |F_n| \le C / \mathrm{diam}_S(F_n)$ when
$0 < \mathrm{diam}_S(F_n)$. -/
theorem IsControlledRightFoelnerSeq.exists_ratio_le_div_wordDiam {S : Set G} {F : ℕ → Finset G}
    (hF : IsControlledRightFoelnerSeq S F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < wordDiam S (F n) →
      ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card ≤ C / (wordDiam S (F n) : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := (isControlledRightFoelnerSeq_iff.mp hF).2
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hdiam : (0 : ℝ) < (wordDiam S (F n) : ℝ) := by exact_mod_cast hn
  have hcard : (0 : ℝ) < ((F n).card : ℝ) := by exact_mod_cast (hF.nonempty n).card_pos
  rw [div_le_div_iff₀ hcard hdiam]
  exact (hbd n).2

/-- A sequence $F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(G)$ is a **controlled left
$S$-Følner sequence** if it is a left $S$-boundary Følner sequence and there exists $C > 0$ such
that for every $n \in \mathbb{N}$, $|\partial_S^L F_n| \cdot \mathrm{diam}_S^R(F_n) \le C |F_n|$ and
$\mathrm{diam}_S^R(F_n) = 0 \implies |\partial_S^L F_n| = 0$. -/
def IsControlledLeftFoelnerSeq (S : Set G) (F : ℕ → Finset G) : Prop :=
  IsLeftBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (rightWordDiam S (F n) = 0 → (folnerLeftBoundary S (F n)).ncard = 0) ∧
    ((folnerLeftBoundary S (F n)).ncard : ℝ) * (rightWordDiam S (F n) : ℝ) ≤ C * (F n).card

/-- Unfolding identity for `Group.IsControlledLeftFoelnerSeq`. -/
theorem isControlledLeftFoelnerSeq_def (S : Set G) (F : ℕ → Finset G) :
    IsControlledLeftFoelnerSeq S F = (IsLeftBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (rightWordDiam S (F n) = 0 → (folnerLeftBoundary S (F n)).ncard = 0) ∧
      ((folnerLeftBoundary S (F n)).ncard : ℝ) * (rightWordDiam S (F n) : ℝ) ≤
        C * (F n).card) := (rfl)

/-- Characterization of `Group.IsControlledLeftFoelnerSeq`. -/
@[simp, grind =] theorem isControlledLeftFoelnerSeq_iff {S : Set G} {F : ℕ → Finset G} :
    IsControlledLeftFoelnerSeq S F ↔ IsLeftBoundaryFoelnerSeq S F ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (rightWordDiam S (F n) = 0 → (folnerLeftBoundary S (F n)).ncard = 0) ∧
      ((folnerLeftBoundary S (F n)).ncard : ℝ) * (rightWordDiam S (F n) : ℝ) ≤
        C * (F n).card := by rfl

/-- For symmetric $S$ ($S^{-1} = S$), $F$ is a controlled left $S$-Følner sequence iff
$n \mapsto F_n^{-1}$ is a controlled right $S$-Følner sequence. -/
theorem isControlledLeftFoelnerSeq_inv_iff [DecidableEq G] {S : Set G} (hinv : S⁻¹ = S)
    {F : ℕ → Finset G} :
    IsControlledLeftFoelnerSeq S F ↔ IsControlledRightFoelnerSeq S (fun n ↦ (F n)⁻¹) := by
  simp only [isControlledLeftFoelnerSeq_iff, isControlledRightFoelnerSeq_iff,
    isLeftBoundaryFoelnerSeq_inv_iff hinv, wordDiam_inv, ncard_folnerRightBoundary_inv hinv]
  have hcard : ∀ n, ((F n)⁻¹).card = (F n).card := fun n ↦
    Finset.card_image_of_injective _ inv_injective
  simp only [hcard]

end ControlledFoelnerSequences

section HasControlledFoelner

/-- A group $G$ **admits a controlled Følner sequence** (`Group.HasControlledFoelnerSeq G`) if
there exist a finite symmetric generating set $S \subseteq G$ containing $1$ and a controlled
right $S$-Følner sequence $F : \mathbb{N} \to \mathcal{P}_{\mathrm{fin}}(G)$. -/
def HasControlledFoelnerSeq (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, IsFiniteSymmGenSet S ∧ ∃ F : ℕ → Finset G, IsControlledRightFoelnerSeq S F

/-- Unfolding identity for `Group.HasControlledFoelnerSeq`. -/
theorem hasControlledFoelnerSeq_def (G : Type*) [Group G] :
    HasControlledFoelnerSeq G =
      (∃ S : Set G, IsFiniteSymmGenSet S ∧ ∃ F : ℕ → Finset G,
        IsControlledRightFoelnerSeq S F) := (rfl)

/-- Characterization of `Group.HasControlledFoelnerSeq`. -/
@[simp, grind =] theorem hasControlledFoelnerSeq_iff {G : Type*} [Group G] :
    HasControlledFoelnerSeq G ↔
      ∃ S : Set G, IsFiniteSymmGenSet S ∧ ∃ F : ℕ → Finset G,
        IsControlledRightFoelnerSeq S F := by rfl

/-- Every group with a controlled Følner sequence is finitely generated. -/
theorem HasControlledFoelnerSeq.fg {G : Type*} [Group G] (h : HasControlledFoelnerSeq G) :
    Group.FG G :=
  let ⟨_, hS, _⟩ := hasControlledFoelnerSeq_iff.mp h; hS.fg

/-- Every group with a controlled Følner sequence admits counting-measure Følner sets. -/
theorem HasControlledFoelnerSeq.hasFoelnerSets {G : Type*} [Group G]
    (h : HasControlledFoelnerSeq G) : TauCeti.HasFoelnerSets G :=
  let ⟨_, hS, _, hF⟩ := hasControlledFoelnerSeq_iff.mp h
  hF.isRightBoundaryFoelnerSeq.hasFoelnerSets hS

/-- Every group with a controlled Følner sequence is amenable in every topological group
topology. -/
theorem HasControlledFoelnerSeq.amenable {G : Type*} [Group G] (h : HasControlledFoelnerSeq G)
    [TopologicalSpace G] [IsTopologicalGroup G] : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets h.hasFoelnerSets

/-- Left-handed characterization of `Group.HasControlledFoelnerSeq`: $G$ has a controlled
Følner sequence iff it admits a finite symmetric generating set $S$ and a controlled left
$S$-Følner sequence. -/
theorem hasControlledFoelnerSeq_iff_left (G : Type*) [Group G] :
    HasControlledFoelnerSeq G ↔
      ∃ S : Set G, IsFiniteSymmGenSet S ∧ ∃ F : ℕ → Finset G,
        IsControlledLeftFoelnerSeq S F := by
  classical
  rw [hasControlledFoelnerSeq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, F, hF⟩
    refine ⟨S, hS, fun n ↦ (F n)⁻¹, ?_⟩
    rw [isControlledLeftFoelnerSeq_inv_iff hS.inv_eq_self]
    simpa only [inv_inv] using hF
  · rintro ⟨S, hS, F, hF⟩
    exact ⟨S, hS, fun n ↦ (F n)⁻¹, (isControlledLeftFoelnerSeq_inv_iff hS.inv_eq_self).mp hF⟩

end HasControlledFoelner

section AsymptoticsAndVolumeBounds

variable {G : Type*} [Group G]

/-- In an infinite group with a finite symmetric generating set `S`, every word-length sphere
$\{g \in G : \ell_S(g) = n\}$ is nonempty. -/
theorem exists_wordLength_eq_of_infinite [Infinite G] {S : Set G} (hS : IsFiniteSymmGenSet S)
    (n : ℕ) : ∃ g : G, cayleyWordLength S g = n := by
  classical
  let S₀ : Finset G := hS.finite.toFinset
  have hS₀ : (S₀ : Set G) = S := hS.finite.coe_toFinset
  have hinf : (Subgroup.closure (S₀ : Set G) : Set G).Infinite := by
    rw [hS₀, hS.closure_eq_top]; exact Set.infinite_univ
  have hpos : 0 < (wordSphereFinset S₀ n).card := by
    rw [card_wordSphereFinset]
    exact one_le_sphericalGrowth_of_infinite hinf n
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  refine ⟨g, ?_⟩
  rw [cayleyWordLength_eq_wordLength hS.one_mem hS.inv_eq_self, ← hS₀]
  exact (mem_wordSphereFinset_iff.mp hg).2

/-- In an infinite group with `IsFiniteSymmGenSet S`, every nonempty finite subset has a nonempty
right Følner boundary. -/
theorem folnerRightBoundary_nonempty_of_infinite [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {F : Finset G} (hF : F.Nonempty) :
    (folnerRightBoundary S F).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclosed : ∀ x ∈ F, ∀ s ∈ S, x * s ∈ F := fun x hx s hs ↦ by
    by_contra hnot
    have hmem : x ∈ folnerRightBoundary S F := mem_folnerRightBoundary_iff.mpr ⟨hx, s, hs, hnot⟩
    rw [hempty] at hmem
    exact hmem
  have hball : ∀ k : ℕ, ∀ x ∈ F, ∀ g ∈ cayleyBall S k, x * g ∈ F := by
    intro k
    induction k with
    | zero =>
      intro x hx g hg
      rw [cayleyBall_zero, Set.mem_singleton_iff] at hg
      simpa [hg] using hx
    | succ k ih =>
      intro x hx g hg
      rw [cayleyBall_succ] at hg
      obtain ⟨u, hu, s, hs, rfl⟩ := hg
      rw [← mul_assoc]
      exact hclosed (x * u) (ih x hx u hu) s hs
  obtain ⟨x₀, hx₀⟩ := hF
  have huniv : (Set.univ : Set G) ⊆ (F : Set G) := fun y _ ↦ by
    obtain ⟨k, hk⟩ := hS.exists_mem_cayleyBall (x₀⁻¹ * y)
    have hmem := hball k x₀ hx₀ (x₀⁻¹ * y) hk
    simpa [← mul_assoc] using hmem
  exact Set.infinite_univ (F.finite_toSet.subset huniv)

/-- In an infinite group, every set in a right boundary Følner sequence has nonempty right
Følner boundary. -/
theorem IsRightBoundaryFoelnerSeq.folnerRightBoundary_nonempty_of_infinite [Infinite G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) {F : ℕ → Finset G}
    (hF : IsRightBoundaryFoelnerSeq S F) (n : ℕ) :
    (folnerRightBoundary S (F n)).Nonempty :=
  Group.folnerRightBoundary_nonempty_of_infinite hS (hF.nonempty n)

/-- In an infinite group, the cardinalities along a right boundary Følner sequence diverge to
`∞`. -/
theorem IsRightBoundaryFoelnerSeq.tendsto_card_atTop_of_infinite [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {F : ℕ → Finset G} (hF : IsRightBoundaryFoelnerSeq S F) :
    Tendsto (fun n ↦ (F n).card) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  have hpos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.tendsto.eventually (gt_mem_nhds hpos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd_pos : 1 ≤ (folnerRightBoundary S (F n)).ncard :=
    (Set.ncard_pos (finite_folnerRightBoundary S (F n))).mpr
      (hF.folnerRightBoundary_nonempty_of_infinite hS n)
  have hcard_pos : (0 : ℝ) < ((F n).card : ℝ) := by exact_mod_cast (hF.nonempty n).card_pos
  have hratio : 1 / ((F n).card : ℝ) < 1 / ((M : ℝ) + 1) := by
    calc 1 / ((F n).card : ℝ)
        ≤ ((folnerRightBoundary S (F n)).ncard : ℝ) / (F n).card :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbd_pos) hcard_pos.le
      _ < 1 / ((M : ℝ) + 1) := hN n hn
  have hlt : (M : ℝ) + 1 < ((F n).card : ℝ) :=
    (one_div_lt_one_div hcard_pos (by positivity)).mp hratio
  have hreal : (M : ℝ) ≤ ((F n).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- In a controlled right Følner sequence on an infinite group, every set has positive word
diameter. -/
theorem IsControlledRightFoelnerSeq.wordDiam_pos_of_infinite [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {F : ℕ → Finset G} (hF : IsControlledRightFoelnerSeq S F)
    (n : ℕ) : 0 < wordDiam S (F n) := by
  by_contra h0
  rw [Nat.not_lt, Nat.le_zero] at h0
  have hncard0 := (((isControlledRightFoelnerSeq_iff.mp hF).2.choose_spec.2 n).1 h0)
  have hne := hF.isRightBoundaryFoelnerSeq.folnerRightBoundary_nonempty_of_infinite hS n
  have hpos := (Set.ncard_pos (finite_folnerRightBoundary S (F n))).mpr hne
  omega

/-- Every nonempty finite set $F \subseteq G$ embeds into the Cayley ball of radius
$\mathrm{diam}_S(F)$, giving $|F| \le \gamma_{G, S}(\mathrm{diam}_S(F))$. -/
theorem card_le_cayleyGrowth_wordDiam {S : Set G} (hS : IsFiniteSymmGenSet S) {F : Finset G}
    (hF : F.Nonempty) : F.card ≤ cayleyGrowth S (wordDiam S F) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hF
  have hsub : ((x₀⁻¹ • F : Finset G) : Set G) ⊆ cayleyBall S (wordDiam S F) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_smul_finset] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    rw [smul_eq_mul]
    have hlen : cayleyWordLength S (x₀⁻¹ * y) ≤ wordDiam S F :=
      (cayleyWordDist_def S x₀ y) ▸ le_wordDiam_of_mem hx₀ hy
    exact hS.cayleyWordLength_le_iff.mp hlen
  have hncard : ((x₀⁻¹ • F : Finset G) : Set G).ncard ≤ cayleyGrowth S (wordDiam S F) := by
    rw [cayleyGrowth_def, ← cayleyBall_def]
    exact Set.ncard_le_ncard hsub (finite_cayleyBall hS.finite (wordDiam S F))
  rwa [Set.ncard_coe_finset, Finset.card_smul_finset] at hncard

/-- Elementary exponential upper bound $\gamma_{G, S}(n) \le |S|^n$ on Cayley growth. -/
theorem cayleyGrowth_le_ncard_pow {S : Set G} (hfin : S.Finite) (n : ℕ) :
    cayleyGrowth S n ≤ S.ncard ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc cayleyGrowth S (n + 1) ≤ cayleyGrowth S n * cayleyGrowth S 1 :=
          cayleyGrowth_add_le hfin n 1
      _ = cayleyGrowth S n * S.ncard := by rw [cayleyGrowth_one]
      _ ≤ S.ncard ^ n * S.ncard := Nat.mul_le_mul_right _ ih
      _ = S.ncard ^ (n + 1) := (pow_succ _ _).symm

/-- Exponential volume bound $|F| \le \exp(\log |S| \cdot \mathrm{diam}_S(F))$ for nonempty
finite subsets $F \subseteq G$. -/
theorem card_le_exp_wordDiam {S : Set G} (hS : IsFiniteSymmGenSet S) {F : Finset G}
    (hF : F.Nonempty) :
    (F.card : ℝ) ≤ Real.exp (Real.log (S.ncard : ℝ) * wordDiam S F) := by
  have hS_pos : (0 : ℝ) < (S.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hS.finite).mpr ⟨1, hS.one_mem⟩
  have hle_nat : F.card ≤ S.ncard ^ wordDiam S F :=
    (card_le_cayleyGrowth_wordDiam hS hF).trans (cayleyGrowth_le_ncard_pow hS.finite _)
  calc (F.card : ℝ)
      ≤ ((S.ncard ^ wordDiam S F : ℕ) : ℝ) := by exact_mod_cast hle_nat
    _ = (S.ncard : ℝ) ^ (wordDiam S F) := by push_cast; rfl
    _ = Real.exp (Real.log (S.ncard : ℝ)) ^ (wordDiam S F) := by rw [Real.exp_log hS_pos]
    _ = Real.exp (Real.log (S.ncard : ℝ) * wordDiam S F) := by
        rw [← Real.exp_nat_mul, mul_comm]

/-- In an infinite group, the word diameters along a right boundary Følner sequence diverge to
`∞`. -/
theorem IsRightBoundaryFoelnerSeq.tendsto_wordDiam_atTop_of_infinite [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) {F : ℕ → Finset G} (hF : IsRightBoundaryFoelnerSeq S F) :
    Tendsto (fun n ↦ wordDiam S (F n)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ :=
    tendsto_atTop_atTop.mp (hF.tendsto_card_atTop_of_infinite hS) (cayleyGrowth S M + 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hlt
  rw [Nat.not_le] at hlt
  have hle := (card_le_cayleyGrowth_wordDiam hS (hF.nonempty n)).trans
    (cayleyGrowth_mono hS.finite hS.one_mem hlt.le)
  have hge := hN n hn
  omega

private lemma list_prod_filter_ne_one [DecidableEq G] (w : List G) :
    (w.filter (fun a ↦ decide (a ≠ (1 : G)))).prod = w.prod := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    by_cases ha : a = 1
    · subst ha
      rw [List.filter_cons_of_neg (by simp), List.prod_cons, one_mul, ih]
    · rw [List.filter_cons_of_pos (by simp [ha]), List.prod_cons, List.prod_cons, ih]

/-- Adjoining `1` to `S` does not change `Group.cayleyWordLength S`. -/
@[simp] theorem cayleyWordLength_insert_one (S : Set G) (g : G) :
    cayleyWordLength (insert (1 : G) S) g = cayleyWordLength S g := by
  classical
  have hdrop : ∀ {w : List G} {x : G},
      Monoid.IsWordOver (insert (1 : G) S) w x →
      Monoid.IsWordOver S (w.filter (fun a ↦ decide (a ≠ (1 : G)))) x := by
    intro w x hw
    refine ⟨fun a ha ↦ ?_, (list_prod_filter_ne_one w).trans hw.2⟩
    have hfa := List.of_mem_filter ha
    rcases hw.1 a (List.mem_of_mem_filter ha) with rfl | haS
    · simp at hfa
    · exact haS
  simp only [cayleyWordLength_eq_setWordLength]
  refine le_antisymm ?_ ?_
  · by_cases hmem : g ∈ Submonoid.closure S
    · obtain ⟨w, hw, hwlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
      exact (Monoid.setWordLength_le_length (hw.mono (Set.subset_insert 1 S))).trans hwlen.le
    · have hnot : g ∉ Submonoid.closure (insert (1 : G) S) := fun h ↦ by
        obtain ⟨w, hw⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp h
        exact hmem (hdrop hw).mem_closure
      rw [Monoid.setWordLength_eq_zero_of_notMem_closure hnot,
        Monoid.setWordLength_eq_zero_of_notMem_closure hmem]
  · by_cases hmem : g ∈ Submonoid.closure (insert (1 : G) S)
    · obtain ⟨w, hw, hwlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
      exact (Monoid.setWordLength_le_length (hdrop hw)).trans
        ((List.length_filter_le _ w).trans hwlen.le)
    · have hnot : g ∉ Submonoid.closure S := fun h ↦
        hmem (Submonoid.closure_mono (Set.subset_insert 1 S) h)
      rw [Monoid.setWordLength_eq_zero_of_notMem_closure hnot,
        Monoid.setWordLength_eq_zero_of_notMem_closure hmem]

/-- Whenever `S⁻¹ = S` (without requiring `1 ∈ S`), `Group.cayleyWordLength S` coincides with
`Group.wordLength S`. -/
theorem cayleyWordLength_eq_wordLength_of_inv_eq {S : Set G} (hinv : S⁻¹ = S) (g : G) :
    cayleyWordLength S g = wordLength S g := by
  have hsym : symmUnit S = insert (1 : G) S := by
    ext x
    simp [symmUnit_def, hinv, Set.mem_insert_iff, or_comm]
  rw [← cayleyWordLength_insert_one S g, cayleyWordLength_eq_setWordLength,
    wordLength_def, hsym]

/-- Adjoining `1` to `S` does not change `Group.cayleyWordDist S`. -/
@[simp] theorem cayleyWordDist_insert_one (S : Set G) (x y : G) :
    cayleyWordDist (insert (1 : G) S) x y = cayleyWordDist S x y := by
  rw [cayleyWordDist_def, cayleyWordDist_def, cayleyWordLength_insert_one]

/-- Adjoining `1` to `S` does not change `Group.wordDiam S`. -/
@[simp] theorem wordDiam_insert_one (S : Set G) (F : Finset G) :
    wordDiam (insert (1 : G) S) F = wordDiam S F := by
  simp only [wordDiam_def, cayleyWordDist_insert_one]

/-- Adjoining `1` to `S` does not change `Group.folnerRightBoundary S`. -/
@[simp] theorem folnerRightBoundary_insert_one (S : Set G) (F : Finset G) :
    folnerRightBoundary (insert (1 : G) S) F = folnerRightBoundary S F := by
  ext x
  simp only [mem_folnerRightBoundary_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx, s, rfl | hs, hxs⟩
    · simp [hx] at hxs
    · exact ⟨hx, s, hs, hxs⟩
  · rintro ⟨hx, s, hs, hxs⟩
    exact ⟨hx, s, Or.inr hs, hxs⟩

/-- Adjoining `1` to `S` does not change `Group.folnerLeftBoundary S`. -/
@[simp] theorem folnerLeftBoundary_insert_one (S : Set G) (F : Finset G) :
    folnerLeftBoundary (insert (1 : G) S) F = folnerLeftBoundary S F := by
  ext x
  simp only [mem_folnerLeftBoundary_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx, s, rfl | hs, hsx⟩
    · simp [hx] at hsx
    · exact ⟨hx, s, hs, hsx⟩
  · rintro ⟨hx, s, hs, hsx⟩
    exact ⟨hx, s, Or.inr hs, hsx⟩

/-- If `S` is a finite symmetric generating set (`S.Finite` and `Group.IsSymmetricGeneratingSet S`),
then `insert 1 S` satisfies `Group.IsFiniteSymmGenSet`. -/
theorem isFiniteSymmGenSet_insert_one {S : Set G} (hfin : S.Finite)
    (hS : IsSymmetricGeneratingSet S) : IsFiniteSymmGenSet (insert (1 : G) S) := by
  refine ⟨hfin.insert 1, Set.mem_insert 1 S, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inv, Set.mem_insert_iff, inv_eq_one]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr (hS.inv_eq ▸ hx)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr (hS.inv_eq ▸ Set.inv_mem_inv.mpr hx)
  · exact top_unique (hS.closure_eq_top ▸ Subgroup.closure_mono (Set.subset_insert 1 S))

/-- Adjoining `1` to `S` preserves `Group.IsRightBoundaryFoelnerSeq`. -/
theorem isRightBoundaryFoelnerSeq_insert_one (S : Set G) (F : ℕ → Finset G) :
    IsRightBoundaryFoelnerSeq (insert (1 : G) S) F ↔ IsRightBoundaryFoelnerSeq S F := by
  simp only [isRightBoundaryFoelnerSeq_iff, folnerRightBoundary_insert_one]

/-- Adjoining `1` to `S` preserves `Group.IsControlledRightFoelnerSeq`. -/
theorem isControlledRightFoelnerSeq_insert_one (S : Set G) (F : ℕ → Finset G) :
    IsControlledRightFoelnerSeq (insert (1 : G) S) F ↔ IsControlledRightFoelnerSeq S F := by
  simp only [isControlledRightFoelnerSeq_iff, isRightBoundaryFoelnerSeq_insert_one,
    wordDiam_insert_one, folnerRightBoundary_insert_one]

/-- Exponential volume bound $|F| \le \exp(\log |\{1\} \cup S| \cdot \mathrm{diam}_S(F))$ for
any finite symmetric generating set `S` (without assuming `1 ∈ S`) and nonempty finite `F`. -/
theorem card_le_exp_wordDiam_of_isSymmetricGeneratingSet {S : Set G} (hfin : S.Finite)
    (hS : IsSymmetricGeneratingSet S) {F : Finset G} (hF : F.Nonempty) :
    (F.card : ℝ) ≤ Real.exp (Real.log ((insert (1 : G) S).ncard : ℝ) * wordDiam S F) := by
  simpa only [wordDiam_insert_one] using
    card_le_exp_wordDiam (isFiniteSymmGenSet_insert_one hfin hS) hF

end AsymptoticsAndVolumeBounds

/-- Characterization of `Group.HasControlledFoelnerSeq` without requiring `1 ∈ S`. -/
theorem hasControlledFoelnerSeq_iff_isSymmetricGeneratingSet (G : Type*) [Group G] :
    HasControlledFoelnerSeq G ↔
      ∃ S : Set G, S.Finite ∧ IsSymmetricGeneratingSet S ∧
        ∃ F : ℕ → Finset G, IsControlledRightFoelnerSeq S F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, F, hF⟩
    exact ⟨S, hS.finite, ⟨hS.inv_eq_self, hS.closure_eq_top⟩, F, hF⟩
  · rintro ⟨S, hfin, hS, F, hF⟩
    exact ⟨insert 1 S, isFiniteSymmGenSet_insert_one hfin hS, F,
      (isControlledRightFoelnerSeq_insert_one S F).mpr hF⟩

section Witnesses

private noncomputable def intSymmBox (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)).map Multiplicative.ofAdd.toEmbedding

private lemma mem_intSymmBox_iff (n : ℕ) (x : Multiplicative ℤ) :
    x ∈ intSymmBox n ↔ -(n + 1 : ℤ) ≤ Multiplicative.toAdd x ∧
      Multiplicative.toAdd x ≤ (n + 1 : ℤ) := by
  simp only [intSymmBox, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Icc]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨Multiplicative.toAdd x, hx, ofAdd_toAdd x⟩⟩

private lemma intSymmBox_nonempty (n : ℕ) : (intSymmBox n).Nonempty :=
  ⟨1, (mem_intSymmBox_iff n 1).mpr ⟨by simp, by simp; omega⟩⟩

private lemma card_intSymmBox (n : ℕ) : (intSymmBox n).card = 2 * n + 3 := by
  rw [intSymmBox, Finset.card_map, Int.card_Icc]
  omega

private lemma cayleyWordLength_intSymmGenSet (x : Multiplicative ℤ) :
    cayleyWordLength intSymmGenSet x = (Multiplicative.toAdd x).natAbs := by
  have hupper : x ∈ cayleyBall intSymmGenSet (Multiplicative.toAdd x).natAbs := by
    let a : ℤ := Multiplicative.toAdd x
    by_cases hnonneg : 0 ≤ a
    · have hx_eq : (Multiplicative.ofAdd (1 : ℤ)) ^ a.natAbs = x :=
        Multiplicative.toAdd.injective
          (by rw [toAdd_pow, toAdd_ofAdd, nsmul_one, Int.natAbs_of_nonneg hnonneg])
      have hmem : (Multiplicative.ofAdd (1 : ℤ)) ^ a.natAbs ∈
          cayleyBall intSymmGenSet a.natAbs :=
        Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inl rfl))
      rwa [hx_eq] at hmem
    · have hx_eq : (Multiplicative.ofAdd (-1 : ℤ)) ^ a.natAbs = x :=
        Multiplicative.toAdd.injective (by
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
          change -a * -1 = a; ring)
      have hmem : (Multiplicative.ofAdd (-1 : ℤ)) ^ a.natAbs ∈
          cayleyBall intSymmGenSet a.natAbs :=
        Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl)))
      rwa [hx_eq] at hmem
  have hlower : ∀ k : ℕ, ∀ y ∈ cayleyBall intSymmGenSet k,
      (Multiplicative.toAdd y).natAbs ≤ k := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [cayleyBall_zero, Set.mem_singleton_iff] at hy
      simp [hy]
    | succ k ih =>
      intro y hy
      rw [cayleyBall_succ] at hy
      obtain ⟨u, hu, s, hs, rfl⟩ := hy
      have ihu := ih u hu
      have hs_abs : (Multiplicative.toAdd s).natAbs ≤ 1 := by
        rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
      rw [toAdd_mul]
      omega
  exact le_antisymm (cayleyWordLength_le_of_mem hupper)
    (hlower _ x (isFiniteSymmGenSet_intSymmGenSet.mem_cayleyBall_cayleyWordLength x))

private lemma wordDiam_intSymmBox (n : ℕ) :
    wordDiam intSymmGenSet (intSymmBox n) = 2 * (n + 1) := by
  refine le_antisymm ?_ ?_
  · refine (wordDiam_le_iff (intSymmBox_nonempty n)).mpr fun x hx y hy ↦ ?_
    obtain ⟨hx1, hx2⟩ := (mem_intSymmBox_iff n x).mp hx
    obtain ⟨hy1, hy2⟩ := (mem_intSymmBox_iff n y).mp hy
    rw [cayleyWordDist_def, cayleyWordLength_intSymmGenSet, toAdd_mul, toAdd_inv]
    omega
  · let x₀ : Multiplicative ℤ := Multiplicative.ofAdd (-(n + 1 : ℤ))
    let y₀ : Multiplicative ℤ := Multiplicative.ofAdd (n + 1 : ℤ)
    have hx₀ : x₀ ∈ intSymmBox n :=
      (mem_intSymmBox_iff n x₀).mpr ⟨by simp [x₀], by simp [x₀]; omega⟩
    have hy₀ : y₀ ∈ intSymmBox n :=
      (mem_intSymmBox_iff n y₀).mpr ⟨by simp [y₀]; omega, by simp [y₀]⟩
    have hdist : cayleyWordDist intSymmGenSet x₀ y₀ = 2 * (n + 1) := by
      rw [cayleyWordDist_def, cayleyWordLength_intSymmGenSet, toAdd_mul, toAdd_inv]
      simp only [x₀, y₀, toAdd_ofAdd]
      omega
    exact hdist ▸ le_wordDiam_of_mem hx₀ hy₀

private lemma folnerRightBoundary_intSymmBox_ncard_le (n : ℕ) :
    (folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard ≤ 2 := by
  let bd : Finset (Multiplicative ℤ) :=
    {Multiplicative.ofAdd (-(n + 1 : ℤ)), Multiplicative.ofAdd (n + 1 : ℤ)}
  have hsub : folnerRightBoundary intSymmGenSet (intSymmBox n) ⊆
      (bd : Set (Multiplicative ℤ)) := by
    intro x hx
    obtain ⟨hxB, s, hs, hxs⟩ := mem_folnerRightBoundary_iff.mp hx
    obtain ⟨hx1, hx2⟩ := (mem_intSymmBox_iff n x).mp hxB
    rw [mem_intSymmBox_iff, toAdd_mul] at hxs
    have hs_bd : -1 ≤ Multiplicative.toAdd s ∧ Multiplicative.toAdd s ≤ 1 := by
      rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
    have hcases : Multiplicative.toAdd x = -(n + 1 : ℤ) ∨
        Multiplicative.toAdd x = (n + 1 : ℤ) := by
      omega
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h
    · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
    · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h))
  exact (Set.ncard_le_ncard hsub bd.finite_toSet).trans
    ((Set.ncard_coe_finset bd).symm ▸ Finset.card_le_two)

/-- Positive `[Nontrivial]` witness: `Multiplicative ℤ` admits a controlled Følner sequence
over `Group.intSymmGenSet` via symmetric intervals `[-(n + 1), n + 1]`. -/
theorem hasControlledFoelnerSeq_multiplicative_int :
    HasControlledFoelnerSeq (Multiplicative ℤ) := by
  refine ⟨intSymmGenSet, isFiniteSymmGenSet_intSymmGenSet, intSymmBox, ?_⟩
  refine ⟨⟨intSymmBox_nonempty, ?_⟩, 2, by positivity, fun n ↦ ⟨?_, ?_⟩⟩
  · have hbound : ∀ n : ℕ,
        ((folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard : ℝ) /
          (intSymmBox n).card ≤ (2 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
      rw [card_intSymmBox]
      have hnc : ((folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard : ℝ) ≤ 2 := by
        exact_mod_cast folnerRightBoundary_intSymmBox_ncard_le n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden : (n : ℝ) + 1 ≤ ((2 * n + 3 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc ((folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard : ℝ) /
            ((2 * n + 3 : ℕ) : ℝ)
          ≤ 2 / ((2 * n + 3 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnc (by positivity)
        _ ≤ 2 / ((n : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) hn_pos hden
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa only [mul_one_div, mul_zero] using ht
    exact squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hbound htend
  · intro h0
    rw [wordDiam_intSymmBox] at h0
    omega
  · rw [wordDiam_intSymmBox, card_intSymmBox]
    have hnc : ((folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard : ℝ) ≤ 2 := by
      exact_mod_cast folnerRightBoundary_intSymmBox_ncard_le n
    have hstep : ((folnerRightBoundary intSymmGenSet (intSymmBox n)).ncard : ℝ) *
        ((2 * (n + 1) : ℕ) : ℝ) ≤ 2 * ((2 * (n + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hnc (Nat.cast_nonneg _)
    have hquad : (2 : ℝ) * ((2 * (n + 1) : ℕ) : ℝ) ≤ 2 * ((2 * n + 3 : ℕ) : ℝ) := by
      push_cast; linarith
    exact hstep.trans hquad

/-- Negative `[Nontrivial]` witness: no free group on a nontrivial alphabet admits a controlled
Følner sequence. -/
theorem not_hasControlledFoelnerSeq_freeGroup {α : Type*} [Nontrivial α] :
    ¬ HasControlledFoelnerSeq (FreeGroup α) := fun h ↦ by
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := discreteTopology_bot _
  exact TauCeti.not_amenable_freeGroup h.amenable

/-- Concrete negative `[Nontrivial]` witness: `FreeGroup (Fin 2)` does not admit a controlled
Følner sequence. -/
theorem not_hasControlledFoelnerSeq_freeGroup_fin2 :
    ¬ HasControlledFoelnerSeq (FreeGroup (Fin 2)) :=
  not_hasControlledFoelnerSeq_freeGroup

end Witnesses

end Group
