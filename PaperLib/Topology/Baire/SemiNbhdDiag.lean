module

public import Mathlib.Basic.Rel
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic

/-!
# Semi-Neighborhoods of the Diagonal and Relation Family Operators

This module develops relational calculus on $X \times X$, semi-neighborhoods of the diagonal,
the refinement preorder and upper closure on relation families, composition and closure operators,
transfinite iterates, and open/clopen subspace restriction equivalences.

## Main declarations

- `TopologicalSpace.diagSlice`, `TopologicalSpace.diagImage`, `TopologicalSpace.diagRestrict`,
  `TopologicalSpace.diagComp`, `TopologicalSpace.vertClosure`, `TopologicalSpace.IsSemiOpenRel`,
  `TopologicalSpace.IsSemiNbhdDiag`, `TopologicalSpace.semiNbhdDiagSet`,
  `TopologicalSpace.diagSlice_closure_eq_biInter_nhds`,
  `TopologicalSpace.closure_eq_biInter_vertClosure_diagComp`.
- `TopologicalSpace.RelFamilyLE`, `TopologicalSpace.RelFamilyEquiv`, `TopologicalSpace.diagId`,
  `TopologicalSpace.diagFamilyRestrict`, `TopologicalSpace.diagUpper`,
  `TopologicalSpace.diagPlus`, `TopologicalSpace.diagVert`, `TopologicalSpace.diagClos`,
  `TopologicalSpace.diagPlusClos`, `TopologicalSpace.diagSeqEval`, `TopologicalSpace.diagIter`,
  `TopologicalSpace.diagClosSeqEval`, `TopologicalSpace.diagClosIter`, and subspace equivalences.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

universe u

/-! ### 1. Relational Calculus and Semi-Neighborhoods of the Diagonal -/

section RelationalCalculus
variable {X : Type*}

/-- Vertical slice $P(x) = \{y \in X \mid (x, y) \in P\}$ of $P \subseteq X \times X$. -/
def diagSlice (P : Set (X × X)) (x : X) : Set X := {y : X | (x, y) ∈ P}

theorem diagSlice_def (P : Set (X × X)) (x : X) : diagSlice P x = {y | (x, y) ∈ P} := by rfl

@[simp, grind =] theorem mem_diagSlice_iff {P : Set (X × X)} {x y : X} :
    y ∈ diagSlice P x ↔ (x, y) ∈ P := by rfl

@[gcongr] theorem diagSlice_mono {P Q : Set (X × X)} (h : P ⊆ Q) (x : X) :
    diagSlice P x ⊆ diagSlice Q x := fun _ hy ↦ mem_diagSlice_iff.mpr (h (mem_diagSlice_iff.mp hy))

/-- Relational image $P(M) = \bigcup_{x \in M} P(x)$ of $M \subseteq X$ under $P$. -/
def diagImage (P : Set (X × X)) (M : Set X) : Set X := ⋃ x ∈ M, diagSlice P x

theorem diagImage_def (P : Set (X × X)) (M : Set X) :
    diagImage P M = ⋃ x ∈ M, diagSlice P x := by rfl

@[simp, grind =] theorem mem_diagImage_iff {P : Set (X × X)} {M : Set X} {y : X} :
    y ∈ diagImage P M ↔ ∃ x ∈ M, (x, y) ∈ P := by simp [diagImage_def]

@[simp] theorem diagImage_empty_right (P : Set (X × X)) : diagImage P ∅ = ∅ := by ext; simp

@[gcongr] theorem diagImage_mono {P Q : Set (X × X)} {M N : Set X} (hPQ : P ⊆ Q) (hMN : M ⊆ N) :
    diagImage P M ⊆ diagImage Q N :=
  fun _ hy ↦ let ⟨x, hx, hxy⟩ := mem_diagImage_iff.mp hy; mem_diagImage_iff.mpr ⟨x, hMN hx, hPQ hxy⟩

/-- Subspace restriction $P|_M \subseteq M \times M$ pulled back along `Subtype.val`. -/
def diagRestrict (P : Set (X × X)) (M : Set X) : Set (M × M) :=
  Prod.map (Subtype.val : M → X) (Subtype.val : M → X) ⁻¹' P

theorem diagRestrict_def (P : Set (X × X)) (M : Set X) :
    diagRestrict P M = Prod.map (Subtype.val : M → X) (Subtype.val : M → X) ⁻¹' P := by rfl

@[simp, grind =] theorem mem_diagRestrict_iff {P : Set (X × X)} {M : Set X} {p : M × M} :
    p ∈ diagRestrict P M ↔ (p.1.1, p.2.1) ∈ P := by rfl

theorem image_diagRestrict (P : Set (X × X)) (M : Set X) :
    Prod.map (Subtype.val : M → X) (Subtype.val : M → X) '' diagRestrict P M = P ∩ M ×ˢ M := by
  ext ⟨x, y⟩; simp only [mem_image, Prod.exists, Subtype.exists, mem_diagRestrict_iff,
    Prod.map_apply, Prod.mk.injEq, mem_inter_iff, mem_prod]
  exact ⟨fun ⟨a, ha, b, hb, hp, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hp, h1 ▸ ha, h2 ▸ hb⟩,
    fun ⟨hp, hx, hy⟩ ↦ ⟨x, hx, y, hy, hp, rfl, rfl⟩⟩

@[simp] theorem diagSlice_diagRestrict (P : Set (X × X)) (M : Set X) (x : M) :
    diagSlice (diagRestrict P M) x = (Subtype.val : M → X) ⁻¹' diagSlice P x.1 := by ext; simp

@[gcongr] theorem diagRestrict_mono {P Q : Set (X × X)} (h : P ⊆ Q) (M : Set X) :
    diagRestrict P M ⊆ diagRestrict Q M :=
  fun _ hp ↦ mem_diagRestrict_iff.mpr (h (mem_diagRestrict_iff.mp hp))

/-- Relational composition
$P \circ Q = \{(x, y) \mid \exists z,\; (x, z) \in P \land (z, y) \in Q\}$. -/
def diagComp (P Q : Set (X × X)) : Set (X × X) := SetRel.comp P Q

theorem diagComp_def (P Q : Set (X × X)) : diagComp P Q = SetRel.comp P Q := by rfl

@[simp, grind =] theorem mem_diagComp_iff {P Q : Set (X × X)} {p : X × X} :
    p ∈ diagComp P Q ↔ ∃ z : X, (p.1, z) ∈ P ∧ (z, p.2) ∈ Q := by rfl

theorem diagComp_assoc (P Q R : Set (X × X)) :
    diagComp (diagComp P Q) R = diagComp P (diagComp Q R) := by
  simp [diagComp_def, SetRel.comp_assoc]

@[gcongr] theorem diagComp_mono {P₁ P₂ Q₁ Q₂ : Set (X × X)} (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) :
    diagComp P₁ Q₁ ⊆ diagComp P₂ Q₂ :=
  fun _ hp ↦ let ⟨z, h1, h2⟩ := mem_diagComp_iff.mp hp; mem_diagComp_iff.mpr ⟨z, hP h1, hQ h2⟩

theorem diagSlice_diagComp (P Q : Set (X × X)) (x : X) :
    diagSlice (diagComp P Q) x = diagImage Q (diagSlice P x) := by ext; simp

theorem diagImage_diagComp (P Q : Set (X × X)) (M : Set X) :
    diagImage (diagComp P Q) M = diagImage Q (diagImage P M) := by
  ext y; simp only [mem_diagImage_iff, mem_diagComp_iff]
  exact ⟨fun ⟨x, hx, z, h1, h2⟩ ↦ ⟨z, ⟨x, hx, h1⟩, h2⟩,
    fun ⟨z, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨x, hx, z, h1, h2⟩⟩

theorem diagRestrict_diagComp_subset (P Q : Set (X × X)) (M : Set X) :
    diagComp (diagRestrict P M) (diagRestrict Q M) ⊆ diagRestrict (diagComp P Q) M :=
  fun _ hp ↦ let ⟨z, h1, h2⟩ := mem_diagComp_iff.mp hp; mem_diagRestrict_iff.mpr
    (mem_diagComp_iff.mpr ⟨z.1, mem_diagRestrict_iff.mp h1, mem_diagRestrict_iff.mp h2⟩)
end RelationalCalculus

section SemiNbhdDiag
variable {X : Type*} [TopologicalSpace X]

/-- Vertical closure $\overline{P}^v = \{(x, y) \mid y \in \overline{P(x)}\}$. -/
def vertClosure (P : Set (X × X)) : Set (X × X) := {p : X × X | p.2 ∈ closure (diagSlice P p.1)}

theorem vertClosure_def (P : Set (X × X)) :
    vertClosure P = {p | p.2 ∈ closure (diagSlice P p.1)} := by rfl

@[simp, grind =] theorem mem_vertClosure_iff {P : Set (X × X)} {p : X × X} :
    p ∈ vertClosure P ↔ p.2 ∈ closure (diagSlice P p.1) := by rfl

@[simp] theorem diagSlice_vertClosure (P : Set (X × X)) (x : X) :
    diagSlice (vertClosure P) x = closure (diagSlice P x) := by ext; simp

theorem subset_vertClosure (P : Set (X × X)) : P ⊆ vertClosure P :=
  fun _ hp ↦ mem_vertClosure_iff.mpr (subset_closure (mem_diagSlice_iff.mp hp))

theorem vertClosure_subset_closure (P : Set (X × X)) : vertClosure P ⊆ closure P := by
  rintro ⟨x, y⟩ hy; rw [mem_vertClosure_iff, mem_closure_iff] at hy; rw [mem_closure_iff]
  intro W hW hxyW; obtain ⟨U, V, _, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxyW
  obtain ⟨z, hzV, hxzP⟩ := hy V hV hyV; exact ⟨(x, z), hUV ⟨hxU, hzV⟩, mem_diagSlice_iff.mp hxzP⟩

@[gcongr] theorem vertClosure_mono {P Q : Set (X × X)} (h : P ⊆ Q) :
    vertClosure P ⊆ vertClosure Q :=
  fun _ hp ↦ mem_vertClosure_iff.mpr (closure_mono (diagSlice_mono h _) (mem_vertClosure_iff.mp hp))

/-- A relation $P \subseteq X \times X$ is *semi-open* if every vertical slice $P(x)$ is open. -/
def IsSemiOpenRel (P : Set (X × X)) : Prop := ∀ x : X, IsOpen (diagSlice P x)

theorem isSemiOpenRel_def (P : Set (X × X)) :
    IsSemiOpenRel P = ∀ x, IsOpen (diagSlice P x) := by rfl

@[simp, grind =] theorem isSemiOpenRel_iff {P : Set (X × X)} :
    IsSemiOpenRel P ↔ ∀ x : X, IsOpen (diagSlice P x) := by rfl

theorem IsSemiOpenRel.isOpen_diagImage {P : Set (X × X)} (hP : IsSemiOpenRel P) (M : Set X) :
    IsOpen (diagImage P M) := isOpen_biUnion fun x _ ↦ isSemiOpenRel_iff.mp hP x

/-- A relation $P \subseteq X \times X$ is a *semi-neighborhood of the diagonal* if
$x \in \mathrm{int}(P(x))$ for every $x \in X$. -/
def IsSemiNbhdDiag (P : Set (X × X)) : Prop := ∀ x : X, x ∈ interior (diagSlice P x)

theorem isSemiNbhdDiag_def (P : Set (X × X)) :
    IsSemiNbhdDiag P = ∀ x, x ∈ interior (diagSlice P x) := by rfl

theorem isSemiNbhdDiag_iff {P : Set (X × X)} :
    IsSemiNbhdDiag P ↔ ∀ x : X, x ∈ interior (diagSlice P x) := by rfl

theorem isSemiNbhdDiag_iff_mem_nhds {P : Set (X × X)} :
    IsSemiNbhdDiag P ↔ ∀ x : X, diagSlice P x ∈ 𝓝 x := by
  simp [isSemiNbhdDiag_iff, mem_interior_iff_mem_nhds]

theorem IsSemiNbhdDiag.refl {P : Set (X × X)} (hP : IsSemiNbhdDiag P) (x : X) : (x, x) ∈ P :=
  mem_diagSlice_iff.mp (interior_subset (isSemiNbhdDiag_iff.mp hP x))

theorem IsSemiNbhdDiag.mono {P Q : Set (X × X)} (hP : IsSemiNbhdDiag P) (hPQ : P ⊆ Q) :
    IsSemiNbhdDiag Q :=
  isSemiNbhdDiag_iff.mpr fun x ↦ interior_mono (diagSlice_mono hPQ x) (isSemiNbhdDiag_iff.mp hP x)

theorem isSemiNbhdDiag_univ : IsSemiNbhdDiag (univ : Set (X × X)) :=
  isSemiNbhdDiag_iff.mpr fun _ ↦ by simp [diagSlice_def]

/-- $P$ is a semi-neighborhood of the diagonal iff $P$ contains a semi-open one. -/
theorem isSemiNbhdDiag_iff_exists_isSemiOpenRel_subset {P : Set (X × X)} :
    IsSemiNbhdDiag P ↔ ∃ Q : Set (X × X), IsSemiOpenRel Q ∧ IsSemiNbhdDiag Q ∧ Q ⊆ P := by
  refine ⟨fun hP ↦ ?_, fun ⟨Q, _, hQ, hQP⟩ ↦ hQ.mono hQP⟩
  let Q : Set (X × X) := {p : X × X | p.2 ∈ interior (diagSlice P p.1)}
  have hQs : ∀ x, diagSlice Q x = interior (diagSlice P x) := fun x ↦ by ext; simp [Q]
  exact ⟨Q, isSemiOpenRel_iff.mpr fun x ↦ hQs x ▸ isOpen_interior,
    isSemiNbhdDiag_iff.mpr fun x ↦ by rw [hQs, interior_interior]; exact isSemiNbhdDiag_iff.mp hP x,
    fun _ hp ↦ mem_diagSlice_iff.mp (interior_subset hp)⟩

theorem IsSemiNbhdDiag.comp {P Q : Set (X × X)} (hP : IsSemiNbhdDiag P) (hQ : IsSemiNbhdDiag Q) :
    IsSemiNbhdDiag (diagComp P Q) :=
  isSemiNbhdDiag_iff.mpr fun x ↦ interior_mono
    (fun _ (hy : _ ∈ diagSlice P x ∩ diagSlice Q x) ↦
      mem_diagSlice_iff.mpr (mem_diagComp_iff.mpr ⟨x, hP.refl x, mem_diagSlice_iff.mp hy.2⟩))
    (by rw [interior_inter]; exact ⟨isSemiNbhdDiag_iff.mp hP x, isSemiNbhdDiag_iff.mp hQ x⟩)

theorem subset_diagComp_left {P Q : Set (X × X)} (hP : IsSemiNbhdDiag P) : Q ⊆ diagComp P Q :=
  fun ⟨x, _⟩ hxy ↦ mem_diagComp_iff.mpr ⟨x, hP.refl x, hxy⟩

theorem subset_diagComp_right {P Q : Set (X × X)} (hQ : IsSemiNbhdDiag Q) : P ⊆ diagComp P Q :=
  fun ⟨_, y⟩ hxy ↦ mem_diagComp_iff.mpr ⟨y, hxy, hQ.refl y⟩

theorem IsSemiNbhdDiag.diagRestrict {P : Set (X × X)} (hP : IsSemiNbhdDiag P) (M : Set X) :
    IsSemiNbhdDiag (diagRestrict P M) := by
  rw [isSemiNbhdDiag_iff_mem_nhds] at hP ⊢
  intro x; rw [diagSlice_diagRestrict, nhds_induced]; exact preimage_mem_comap (hP x.1)

variable (X) in
/-- The family $\mathfrak{S}(X)$ of all semi-neighborhoods of the diagonal of $X$. -/
def semiNbhdDiagSet : Set (Set (X × X)) := {P : Set (X × X) | IsSemiNbhdDiag P}

variable (X) in
theorem semiNbhdDiagSet_def : semiNbhdDiagSet X = {P | IsSemiNbhdDiag P} := by rfl

@[simp, grind =] theorem mem_semiNbhdDiagSet_iff {P : Set (X × X)} :
    P ∈ semiNbhdDiagSet X ↔ IsSemiNbhdDiag P := by rfl

/-- Slice characterization $\overline{P}(x) = \bigcap_{U \in \mathcal{N}(x)} \overline{P(U)}$. -/
theorem diagSlice_closure_eq_biInter_nhds (P : Set (X × X)) (x : X) :
    diagSlice (closure P) x = ⋂ U ∈ 𝓝 x, closure (diagImage P U) := by
  ext y; simp only [mem_diagSlice_iff, mem_iInter]; constructor
  · intro hxy U hU; rw [mem_closure_iff_nhds] at hxy ⊢; intro V hV
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hxy (U ×ˢ V) (prod_mem_nhds hU hV)
    exact ⟨b, hb, mem_diagImage_iff.mpr ⟨a, ha, hab⟩⟩
  · intro h; rw [mem_closure_iff_nhds]; intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨b, hbV, hbP⟩ := mem_closure_iff_nhds.mp (h U hU) V hV
    obtain ⟨a, haU, habP⟩ := mem_diagImage_iff.mp hbP; exact ⟨(a, b), hUV ⟨haU, hbV⟩, habP⟩

/-- Representation $\overline{P} = \bigcap_{Q \in \mathfrak{S}(X)} \overline{Q \circ P}^v$. -/
theorem closure_eq_biInter_vertClosure_diagComp (P : Set (X × X)) :
    closure P = ⋂ Q ∈ semiNbhdDiagSet X, vertClosure (diagComp Q P) := by
  ext ⟨x, y⟩; rw [← mem_diagSlice_iff, diagSlice_closure_eq_biInter_nhds]
  simp only [mem_iInter, mem_semiNbhdDiagSet_iff, mem_vertClosure_iff, diagSlice_diagComp]
  refine ⟨fun h Q hQ ↦ h (diagSlice Q x) (isSemiNbhdDiag_iff_mem_nhds.mp hQ x), fun h U hU ↦ ?_⟩
  let Q : Set (X × X) := {p : X × X | p.1 = x → p.2 ∈ U}
  have hQ : IsSemiNbhdDiag Q := isSemiNbhdDiag_iff_mem_nhds.mpr fun z ↦ by
    by_cases hzx : z = x
    · subst hzx; convert hU using 1; ext; simp [Q]
    · convert univ_mem using 1; ext; simp [Q, hzx]
  have hslice : diagSlice Q x = U := by ext; simp [Q]
  simpa [hslice] using h Q hQ
end SemiNbhdDiag

/-! ### 2. Refinement Preorder and Transfinite Iteration Operators -/

section PreorderAndOperators

/-- Refinement preorder $\mathcal{P} \preccurlyeq \mathcal{Q}$ on relation families. -/
def RelFamilyLE {X : Type*} (ℱ 𝒢 : Set (Set (X × X))) : Prop := ∀ Q ∈ 𝒢, ∃ P ∈ ℱ, P ⊆ Q

theorem relFamilyLE_def {X : Type*} (ℱ 𝒢 : Set (Set (X × X))) :
    RelFamilyLE ℱ 𝒢 = ∀ Q ∈ 𝒢, ∃ P ∈ ℱ, P ⊆ Q := by rfl

theorem relFamilyLE_iff {X : Type*} {ℱ 𝒢 : Set (Set (X × X))} :
    RelFamilyLE ℱ 𝒢 ↔ ∀ Q ∈ 𝒢, ∃ P ∈ ℱ, P ⊆ Q := by rfl

theorem RelFamilyLE.refl {X : Type*} (ℱ : Set (Set (X × X))) : RelFamilyLE ℱ ℱ :=
  fun Q hQ ↦ ⟨Q, hQ, Subset.rfl⟩

theorem RelFamilyLE.trans {X : Type*} {ℱ 𝒢 ℋ : Set (Set (X × X))}
    (h1 : RelFamilyLE ℱ 𝒢) (h2 : RelFamilyLE 𝒢 ℋ) : RelFamilyLE ℱ ℋ :=
  fun R hR ↦ let ⟨Q, hQ, hQR⟩ := h2 R hR; let ⟨P, hP, hPQ⟩ := h1 Q hQ; ⟨P, hP, hPQ.trans hQR⟩

theorem relFamilyLE_of_superset {X : Type*} {ℱ 𝒢 : Set (Set (X × X))} (h : 𝒢 ⊆ ℱ) :
    RelFamilyLE ℱ 𝒢 := fun Q hQ ↦ ⟨Q, h hQ, Subset.rfl⟩

/-- Mutual refinement equivalence $\mathcal{P} \sim \mathcal{Q}$ on relation families. -/
def RelFamilyEquiv {X : Type*} (ℱ 𝒢 : Set (Set (X × X))) : Prop :=
  RelFamilyLE ℱ 𝒢 ∧ RelFamilyLE 𝒢 ℱ

theorem relFamilyEquiv_def {X : Type*} (ℱ 𝒢 : Set (Set (X × X))) :
    RelFamilyEquiv ℱ 𝒢 = (RelFamilyLE ℱ 𝒢 ∧ RelFamilyLE 𝒢 ℱ) := by rfl

@[simp, grind =] theorem relFamilyEquiv_iff {X : Type*} {ℱ 𝒢 : Set (Set (X × X))} :
    RelFamilyEquiv ℱ 𝒢 ↔ RelFamilyLE ℱ 𝒢 ∧ RelFamilyLE 𝒢 ℱ := by rfl

/-- Identity operator $\mathsf{P}(\mathcal{P}) = \mathcal{P}$ on relation families. -/
def diagId {X : Type*} (ℱ : Set (Set (X × X))) : Set (Set (X × X)) := ℱ

theorem diagId_def {X : Type*} (ℱ : Set (Set (X × X))) : diagId ℱ = ℱ := by rfl

@[simp] theorem diagId_apply {X : Type*} (ℱ : Set (Set (X × X))) : diagId ℱ = ℱ := by rfl

/-- Subspace restriction $\mathcal{P}|_Y = \{P|_Y \mid P \in \mathcal{P}\}$ of a relation family. -/
def diagFamilyRestrict {X : Type*} (ℱ : Set (Set (X × X))) (Y : Set X) : Set (Set (Y × Y)) :=
  (fun P ↦ diagRestrict P Y) '' ℱ

theorem diagFamilyRestrict_def {X : Type*} (ℱ : Set (Set (X × X))) (Y : Set X) :
    diagFamilyRestrict ℱ Y = (fun P ↦ diagRestrict P Y) '' ℱ := by rfl

@[simp, grind =] theorem mem_diagFamilyRestrict_iff {X : Type*} {ℱ : Set (Set (X × X))}
    {Y : Set X} {Q : Set (Y × Y)} :
    Q ∈ diagFamilyRestrict ℱ Y ↔ ∃ P ∈ ℱ, diagRestrict P Y = Q := by rfl

theorem relFamilyLE_diagFamilyRestrict {X : Type*} {ℱ 𝒢 : Set (Set (X × X))}
    (h : RelFamilyLE ℱ 𝒢) (Y : Set X) :
    RelFamilyLE (diagFamilyRestrict ℱ Y) (diagFamilyRestrict 𝒢 Y) := by
  rintro _ ⟨Q, hQ, rfl⟩; obtain ⟨P, hP, hPQ⟩ := h Q hQ
  exact ⟨diagRestrict P Y, ⟨P, hP, rfl⟩, diagRestrict_mono hPQ Y⟩

private noncomputable def diagGenSeqEval {X : Type u} (cl : Set (X × X) → Set (X × X))
    (γ : Ordinal.{u}) (S : Ordinal.{u} → Set (X × X)) : Set (X × X) :=
  Ordinal.limitRecOn γ ∅ (fun β acc ↦ if β = 0 then cl (S 0) else cl (diagComp acc (S β)))
    (fun β _ ih ↦ cl (⋃ α : {α : Ordinal.{u} // α < β}, ih α.1 α.2))

private lemma diagGenSeqEval_zero {X : Type u} (cl : Set (X × X) → Set (X × X))
    (S : Ordinal.{u} → Set (X × X)) : diagGenSeqEval cl 0 S = ∅ := by simp [diagGenSeqEval]

private lemma diagGenSeqEval_one {X : Type u} (cl : Set (X × X) → Set (X × X))
    (S : Ordinal.{u} → Set (X × X)) : diagGenSeqEval cl 1 S = cl (S 0) := by
  rw [(zero_add (1 : Ordinal.{u})).symm]; dsimp only [diagGenSeqEval]
  rw [Ordinal.limitRecOn_add_one]; simp

private lemma diagGenSeqEval_add_one_of_ne_zero {X : Type u} (cl : Set (X × X) → Set (X × X))
    {β : Ordinal.{u}} (hβ : β ≠ 0) (S : Ordinal.{u} → Set (X × X)) :
    diagGenSeqEval cl (β + 1) S = cl (diagComp (diagGenSeqEval cl β S) (S β)) := by
  simp [diagGenSeqEval, hβ]

private lemma diagGenSeqEval_of_isSuccLimit {X : Type u} (cl : Set (X × X) → Set (X × X))
    {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (S : Ordinal.{u} → Set (X × X)) :
    diagGenSeqEval cl β S = cl (⋃ α : {α : Ordinal.{u} // α < β}, diagGenSeqEval cl α.1 S) := by
  simp [diagGenSeqEval, Ordinal.limitRecOn_limit _ _ _ _ hβ]

private lemma diagGenSeqEval_mono {X : Type u} {cl : Set (X × X) → Set (X × X)}
    (hcl : Monotone cl) {γ : Ordinal.{u}} {S T : Ordinal.{u} → Set (X × X)}
    (h : ∀ α < γ, S α ⊆ T α) : diagGenSeqEval cl γ S ⊆ diagGenSeqEval cl γ T := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp [diagGenSeqEval_zero]
  | add_one β ih =>
    by_cases hβ : β = 0
    · subst hβ; rw [zero_add, diagGenSeqEval_one, diagGenSeqEval_one]
      exact hcl (h 0 (by rw [zero_add]; exact zero_lt_one))
    · rw [diagGenSeqEval_add_one_of_ne_zero cl hβ, diagGenSeqEval_add_one_of_ne_zero cl hβ]
      exact hcl (diagComp_mono (ih fun α hα ↦ h α (hα.trans (Order.lt_add_one_iff.mpr le_rfl)))
        (h β (Order.lt_add_one_iff.mpr le_rfl)))
  | limit β hlim ih =>
    rw [diagGenSeqEval_of_isSuccLimit cl hlim, diagGenSeqEval_of_isSuccLimit cl hlim]
    exact hcl (iUnion_mono fun α ↦ ih α.1 α.2 fun δ hδ ↦ h δ (hδ.trans α.2))

private lemma diagGenSeqEval_mono_ord {X : Type u} [TopologicalSpace X]
    {cl : Set (X × X) → Set (X × X)} (hcl : ∀ A, A ⊆ cl A) {α β : Ordinal.{u}}
    (hα0 : 0 < α) (hαβ : α ≤ β) {S : Ordinal.{u} → Set (X × X)}
    (hS : ∀ δ < β, IsSemiNbhdDiag (S δ)) : diagGenSeqEval cl α S ⊆ diagGenSeqEval cl β S := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (not_lt_bot (hα0.trans_le hαβ)).elim
  | add_one δ ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt; · exact Subset.rfl
    have hle : α ≤ δ := Order.lt_add_one_iff.mp hlt
    rw [diagGenSeqEval_add_one_of_ne_zero cl (pos_iff_ne_zero.mp (hα0.trans_le hle))]
    exact (ih hle (fun η hη ↦ hS η (hη.trans (Order.lt_add_one_iff.mpr le_rfl)))).trans
      ((subset_diagComp_right (hS δ (Order.lt_add_one_iff.mpr le_rfl))).trans (hcl _))
  | limit δ hlim _ =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt; · exact Subset.rfl
    rw [diagGenSeqEval_of_isSuccLimit cl hlim]
    exact (subset_iUnion (fun (η : {η : Ordinal.{u} // η < δ}) ↦ diagGenSeqEval cl η.1 S)
      ⟨α, hlt⟩).trans (hcl _)

/-- Transfinite sequence evaluation $\mathsf{p}_\gamma(S)$. -/
noncomputable def diagSeqEval {X : Type u} (γ : Ordinal.{u})
    (S : Ordinal.{u} → Set (X × X)) : Set (X × X) := diagGenSeqEval id γ S

@[simp] theorem diagSeqEval_zero {X : Type u} (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval 0 S = ∅ := diagGenSeqEval_zero id S

@[simp] theorem diagSeqEval_one {X : Type u} (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval 1 S = S 0 := diagGenSeqEval_one id S

theorem diagSeqEval_add_one_of_ne_zero {X : Type u} {β : Ordinal.{u}} (hβ : β ≠ 0)
    (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval (β + 1) S = diagComp (diagSeqEval β S) (S β) :=
  diagGenSeqEval_add_one_of_ne_zero id hβ S

theorem diagSeqEval_of_isSuccLimit {X : Type u} {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β)
    (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval β S = ⋃ α : {α : Ordinal.{u} // α < β}, diagSeqEval α.1 S :=
  diagGenSeqEval_of_isSuccLimit id hβ S

@[simp] theorem diagSeqEval_two {X : Type u} (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval 2 S = diagComp (S 0) (S 1) := by
  rw [← one_add_one_eq_two, diagSeqEval_add_one_of_ne_zero one_ne_zero, diagSeqEval_one]

theorem diagSeqEval_mono {X : Type u} {γ : Ordinal.{u}}
    {S T : Ordinal.{u} → Set (X × X)} (h : ∀ α < γ, S α ⊆ T α) :
    diagSeqEval γ S ⊆ diagSeqEval γ T := diagGenSeqEval_mono monotone_id h

private def diagGenIter {X : Type u} (cl : Set (X × X) → Set (X × X))
    (γ : Ordinal.{u}) (ℱ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {R : Set (X × X) | ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ diagGenSeqEval cl γ S = R}

private lemma diagGenIter_zero {X : Type u} (cl : Set (X × X) → Set (X × X))
    (ℱ : Set (Set (X × X))) : diagGenIter cl 0 ℱ = {∅} := by
  ext R; simp only [diagGenIter, Set.mem_ofPred_eq, diagGenSeqEval_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hR⟩ ↦ hR.symm, fun hR ↦ ⟨fun _ ↦ ∅, fun _ hα ↦ (not_lt_bot hα).elim, hR.symm⟩⟩

private lemma diagGenIter_one {X : Type u} (cl : Set (X × X) → Set (X × X))
    (ℱ : Set (Set (X × X))) : diagGenIter cl 1 ℱ = cl '' ℱ := by
  ext R; simp only [diagGenIter, Set.mem_ofPred_eq, diagGenSeqEval_one, mem_image]
  exact ⟨fun ⟨S, hS, hR⟩ ↦ ⟨S 0, hS 0 zero_lt_one, hR⟩,
    fun ⟨P, hP, hR⟩ ↦ ⟨fun _ ↦ P, fun _ _ ↦ hP, hR⟩⟩

private lemma diagGenIter_two {X : Type u} (cl : Set (X × X) → Set (X × X))
    (ℱ : Set (Set (X × X))) :
    diagGenIter cl 2 ℱ = {R | ∃ P ∈ ℱ, ∃ Q ∈ ℱ, cl (diagComp (cl P) Q) = R} := by
  have hev : ∀ S : Ordinal.{u} → Set (X × X),
      diagGenSeqEval cl 2 S = cl (diagComp (cl (S 0)) (S 1)) := fun S ↦ by
    rw [← one_add_one_eq_two, diagGenSeqEval_add_one_of_ne_zero cl one_ne_zero, diagGenSeqEval_one]
  ext R; simp only [diagGenIter, Set.mem_ofPred_eq, hev]
  refine ⟨fun ⟨S, hS, hR⟩ ↦ ⟨S 0, hS 0 (zero_lt_one.trans one_lt_two), S 1, hS 1 one_lt_two, hR⟩,
    fun ⟨P, hP, Q, hQ, hR⟩ ↦ ⟨fun α ↦ if α = 0 then P else Q, fun α _ ↦ ?_, by simpa using hR⟩⟩
  dsimp only; split_ifs <;> assumption

private lemma relFamilyLE_diagGenIter_mono {X : Type u} {cl : Set (X × X) → Set (X × X)}
    (hcl : Monotone cl) (γ : Ordinal.{u}) {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagGenIter cl γ ℱ) (diagGenIter cl γ 𝒢) := by
  classical
  rintro _ ⟨T, hT, rfl⟩
  choose S hS using fun α : Ordinal.{u} ↦ show ∃ P, α < γ → P ∈ ℱ ∧ P ⊆ T α from
    if hα : α < γ then let ⟨P, hP, hPT⟩ := h (T α) (hT α hα); ⟨P, fun _ ↦ ⟨hP, hPT⟩⟩
    else ⟨∅, fun h' ↦ (hα h').elim⟩
  exact ⟨diagGenSeqEval cl γ S, ⟨S, fun α hα ↦ (hS α hα).1, rfl⟩,
    diagGenSeqEval_mono hcl fun α hα ↦ (hS α hα).2⟩

/-- Transfinite iterate
$\mathsf{P}_\gamma(\mathcal{P}) = \{\mathsf{p}_\gamma(S) \mid S \in \mathcal{P}^\gamma\}$. -/
def diagIter {X : Type u} (γ : Ordinal.{u}) (ℱ : Set (Set (X × X))) : Set (Set (X × X)) :=
  diagGenIter id γ ℱ

theorem diagIter_def {X : Type u} (γ : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    diagIter γ ℱ = {R | ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ diagSeqEval γ S = R} := by rfl

@[simp, grind =] theorem mem_diagIter_iff {X : Type u} {γ : Ordinal.{u}}
    {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagIter γ ℱ ↔ ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ diagSeqEval γ S = R := by rfl

@[simp] theorem diagIter_zero {X : Type u} (ℱ : Set (Set (X × X))) : diagIter 0 ℱ = {∅} :=
  diagGenIter_zero id ℱ

@[simp] theorem diagIter_one {X : Type u} (ℱ : Set (Set (X × X))) : diagIter 1 ℱ = ℱ :=
  (diagGenIter_one id ℱ).trans (image_id ℱ)

theorem diagIter_two {X : Type u} (ℱ : Set (Set (X × X))) :
    diagIter 2 ℱ = {R : Set (X × X) | ∃ P ∈ ℱ, ∃ Q ∈ ℱ, diagComp P Q = R} := diagGenIter_two id ℱ

theorem relFamilyLE_diagIter_mono {X : Type u} (γ : Ordinal.{u})
    {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagIter γ ℱ) (diagIter γ 𝒢) := relFamilyLE_diagGenIter_mono monotone_id γ h

section TopologicalOperators
variable {X : Type u} [TopologicalSpace X]

/-- Upper closure $\mathsf{P}^e(\mathcal{P})$ in $\mathfrak{S}(X)$. -/
def diagUpper (ℱ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {R ∈ semiNbhdDiagSet X | ∃ P ∈ ℱ, P ⊆ R}

theorem diagUpper_def (ℱ : Set (Set (X × X))) :
    diagUpper ℱ = {R ∈ semiNbhdDiagSet X | ∃ P ∈ ℱ, P ⊆ R} := by rfl

@[simp, grind =] theorem mem_diagUpper_iff {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagUpper ℱ ↔ IsSemiNbhdDiag R ∧ ∃ P ∈ ℱ, P ⊆ R := by rfl

theorem relFamilyLE_iff_diagUpper_superset {ℱ 𝒢 : Set (Set (X × X))}
    (h𝒢 : 𝒢 ⊆ semiNbhdDiagSet X) : RelFamilyLE ℱ 𝒢 ↔ diagUpper 𝒢 ⊆ diagUpper ℱ :=
  ⟨fun h _ hR ↦ let ⟨hRn, Q, hQ, hQR⟩ := mem_diagUpper_iff.mp hR
    let ⟨P, hP, hPQ⟩ := h Q hQ; mem_diagUpper_iff.mpr ⟨hRn, P, hP, hPQ.trans hQR⟩,
   fun h _ hQ ↦ (mem_diagUpper_iff.mp (h (mem_diagUpper_iff.mpr ⟨h𝒢 hQ, _, hQ, Subset.rfl⟩))).2⟩

theorem relFamilyEquiv_iff_diagUpper_eq {ℱ 𝒢 : Set (Set (X × X))}
    (hℱ : ℱ ⊆ semiNbhdDiagSet X) (h𝒢 : 𝒢 ⊆ semiNbhdDiagSet X) :
    RelFamilyEquiv ℱ 𝒢 ↔ diagUpper ℱ = diagUpper 𝒢 := by
  rw [relFamilyEquiv_iff, relFamilyLE_iff_diagUpper_superset h𝒢,
    relFamilyLE_iff_diagUpper_superset hℱ, Subset.antisymm_iff, and_comm]

/-- Left semi-neighborhood composition operator $\mathsf{P}_+(\mathcal{P})$. -/
def diagPlus (ℱ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {R : Set (X × X) | ∃ Q ∈ semiNbhdDiagSet X, ∃ P ∈ ℱ, diagComp Q P = R}

theorem diagPlus_def (ℱ : Set (Set (X × X))) :
    diagPlus ℱ = {R | ∃ Q ∈ semiNbhdDiagSet X, ∃ P ∈ ℱ, diagComp Q P = R} := by rfl

theorem mem_diagPlus_iff {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagPlus ℱ ↔ ∃ Q ∈ semiNbhdDiagSet X, ∃ P ∈ ℱ, diagComp Q P = R := by rfl

theorem diagPlus_semiNbhdDiagSet_eq_diagIter_two :
    diagPlus (semiNbhdDiagSet X) = diagIter 2 (semiNbhdDiagSet X) := by
  rw [diagPlus_def, diagIter_two]

theorem relFamilyLE_diagPlus_mono {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagPlus ℱ) (diagPlus 𝒢) := by
  rintro _ ⟨Q, hQ, G, hG, rfl⟩; obtain ⟨F, hF, hFG⟩ := h G hG
  exact ⟨diagComp Q F, ⟨Q, hQ, F, hF, rfl⟩, diagComp_mono Subset.rfl hFG⟩

/-- Vertical closure operator
$\mathsf{P}^v(\mathcal{P}) = \{\overline{P}^v \mid P \in \mathcal{P}\}$. -/
def diagVert (ℱ : Set (Set (X × X))) : Set (Set (X × X)) := vertClosure '' ℱ

theorem diagVert_def (ℱ : Set (Set (X × X))) : diagVert ℱ = vertClosure '' ℱ := by rfl

@[simp, grind =] theorem mem_diagVert_iff {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagVert ℱ ↔ ∃ P ∈ ℱ, vertClosure P = R := by rfl

theorem relFamilyLE_diagVert_mono {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagVert ℱ) (diagVert 𝒢) := by
  rintro _ ⟨G, hG, rfl⟩; obtain ⟨F, hF, hFG⟩ := h G hG
  exact ⟨vertClosure F, ⟨F, hF, rfl⟩, vertClosure_mono hFG⟩

/-- Product closure operator
$\mathsf{P}^c(\mathcal{P}) = \{\overline{P} \mid P \in \mathcal{P}\}$. -/
def diagClos (ℱ : Set (Set (X × X))) : Set (Set (X × X)) := closure '' ℱ

theorem diagClos_def (ℱ : Set (Set (X × X))) : diagClos ℱ = closure '' ℱ := by rfl

@[simp, grind =] theorem mem_diagClos_iff {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagClos ℱ ↔ ∃ P ∈ ℱ, closure P = R := by rfl

theorem relFamilyLE_diagClos_mono {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagClos ℱ) (diagClos 𝒢) := by
  rintro _ ⟨G, hG, rfl⟩; obtain ⟨F, hF, hFG⟩ := h G hG
  exact ⟨closure F, ⟨F, hF, rfl⟩, closure_mono hFG⟩

/-- Combined composition and vertical closure operator
$\mathsf{P}_+^c(\mathcal{P}) = \mathsf{P}^v(\mathsf{P}_+(\mathcal{P}))$. -/
def diagPlusClos (ℱ : Set (Set (X × X))) : Set (Set (X × X)) := diagVert (diagPlus ℱ)

theorem diagPlusClos_def (ℱ : Set (Set (X × X))) :
    diagPlusClos ℱ = diagVert (diagPlus ℱ) := by rfl

theorem mem_diagPlusClos_iff {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagPlusClos ℱ ↔
      ∃ Q ∈ semiNbhdDiagSet X, ∃ P ∈ ℱ, vertClosure (diagComp Q P) = R := by
  rw [diagPlusClos_def]; simp only [mem_diagVert_iff, mem_diagPlus_iff]
  exact ⟨fun ⟨_, ⟨Q, hQ, P, hP, hPQ⟩, hR⟩ ↦ ⟨Q, hQ, P, hP, hPQ ▸ hR⟩,
    fun ⟨Q, hQ, P, hP, hR⟩ ↦ hR ▸ ⟨diagComp Q P, ⟨Q, hQ, P, hP, rfl⟩, rfl⟩⟩

theorem relFamilyLE_diagPlusClos_mono {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagPlusClos ℱ) (diagPlusClos 𝒢) := by
  rw [diagPlusClos_def, diagPlusClos_def]
  exact relFamilyLE_diagVert_mono (relFamilyLE_diagPlus_mono h)

/-- Refinement inequalities among $\mathsf{P}, \mathsf{P}_+, \mathsf{P}^v, \mathsf{P}^c,
and $\mathsf{P}_+^c$. -/
theorem relFamilyLE_diagPlus (ℱ : Set (Set (X × X))) : RelFamilyLE ℱ (diagPlus ℱ) := by
  rintro _ ⟨Q, hQ, P, hP, rfl⟩; exact ⟨P, hP, subset_diagComp_left (mem_semiNbhdDiagSet_iff.mp hQ)⟩

theorem relFamilyLE_diagPlus_diagPlusClos (ℱ : Set (Set (X × X))) :
    RelFamilyLE (diagPlus ℱ) (diagPlusClos ℱ) := by
  rw [diagPlusClos_def]; rintro _ ⟨R, hR, rfl⟩; exact ⟨R, hR, subset_vertClosure R⟩

theorem relFamilyLE_diagVert (ℱ : Set (Set (X × X))) : RelFamilyLE ℱ (diagVert ℱ) := by
  rintro _ ⟨P, hP, rfl⟩; exact ⟨P, hP, subset_vertClosure P⟩

theorem relFamilyLE_diagVert_diagClos (ℱ : Set (Set (X × X))) :
    RelFamilyLE (diagVert ℱ) (diagClos ℱ) := by
  rintro _ ⟨P, hP, rfl⟩; exact ⟨vertClosure P, ⟨P, hP, rfl⟩, vertClosure_subset_closure P⟩

theorem relFamilyLE_diagClos_diagPlusClos (ℱ : Set (Set (X × X))) :
    RelFamilyLE (diagClos ℱ) (diagPlusClos ℱ) := by
  intro R hR; obtain ⟨Q, hQ, P, hP, rfl⟩ := mem_diagPlusClos_iff.mp hR
  refine ⟨closure P, ⟨P, hP, rfl⟩, ?_⟩
  rw [closure_eq_biInter_vertClosure_diagComp P]; exact biInter_subset_of_mem hQ

/-- Transfinite closed sequence evaluation $\mathsf{p}_\gamma^c(S)$. -/
noncomputable def diagClosSeqEval (γ : Ordinal.{u})
    (S : Ordinal.{u} → Set (X × X)) : Set (X × X) := diagGenSeqEval closure γ S

@[simp] theorem diagClosSeqEval_zero (S : Ordinal.{u} → Set (X × X)) :
    diagClosSeqEval 0 S = ∅ := diagGenSeqEval_zero closure S

@[simp] theorem diagClosSeqEval_one (S : Ordinal.{u} → Set (X × X)) :
    diagClosSeqEval 1 S = closure (S 0) := diagGenSeqEval_one closure S

theorem diagClosSeqEval_add_one_of_ne_zero {β : Ordinal.{u}} (hβ : β ≠ 0)
    (S : Ordinal.{u} → Set (X × X)) :
    diagClosSeqEval (β + 1) S = closure (diagComp (diagClosSeqEval β S) (S β)) :=
  diagGenSeqEval_add_one_of_ne_zero closure hβ S

theorem diagClosSeqEval_of_isSuccLimit {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β)
    (S : Ordinal.{u} → Set (X × X)) : diagClosSeqEval β S =
      closure (⋃ α : {α : Ordinal.{u} // α < β}, diagClosSeqEval α.1 S) :=
  diagGenSeqEval_of_isSuccLimit closure hβ S

@[simp] theorem diagClosSeqEval_two (S : Ordinal.{u} → Set (X × X)) :
    diagClosSeqEval 2 S = closure (diagComp (closure (S 0)) (S 1)) := by
  rw [← one_add_one_eq_two, diagClosSeqEval_add_one_of_ne_zero one_ne_zero, diagClosSeqEval_one]

theorem diagClosSeqEval_mono {γ : Ordinal.{u}}
    {S T : Ordinal.{u} → Set (X × X)} (h : ∀ α < γ, S α ⊆ T α) :
    diagClosSeqEval γ S ⊆ diagClosSeqEval γ T :=
  diagGenSeqEval_mono (fun _ _ hAB ↦ closure_mono hAB) h

theorem diagSeqEval_subset_diagClosSeqEval (γ : Ordinal.{u}) (S : Ordinal.{u} → Set (X × X)) :
    diagSeqEval γ S ⊆ diagClosSeqEval γ S := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    by_cases hβ : β = 0
    · subst hβ; rw [zero_add, diagSeqEval_one, diagClosSeqEval_one]; exact subset_closure
    · rw [diagSeqEval_add_one_of_ne_zero hβ, diagClosSeqEval_add_one_of_ne_zero hβ]
      exact (diagComp_mono ih Subset.rfl).trans subset_closure
  | limit β hlim ih =>
    rw [diagSeqEval_of_isSuccLimit hlim, diagClosSeqEval_of_isSuccLimit hlim]
    exact (iUnion_mono fun (α : {α : Ordinal.{u} // α < β}) ↦ ih α.1 α.2).trans subset_closure

/-- Transfinite closed iterate
$\mathsf{P}_\gamma^c(\mathcal{P}) = \{\mathsf{p}_\gamma^c(S) \mid S \in \mathcal{P}^\gamma\}$. -/
def diagClosIter (γ : Ordinal.{u}) (ℱ : Set (Set (X × X))) : Set (Set (X × X)) :=
  diagGenIter closure γ ℱ

theorem diagClosIter_def (γ : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    diagClosIter γ ℱ = {R | ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ diagClosSeqEval γ S = R} := by rfl

@[simp, grind =] theorem mem_diagClosIter_iff {γ : Ordinal.{u}}
    {ℱ : Set (Set (X × X))} {R : Set (X × X)} :
    R ∈ diagClosIter γ ℱ ↔ ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ diagClosSeqEval γ S = R := by rfl

@[simp] theorem diagClosIter_zero (ℱ : Set (Set (X × X))) : diagClosIter 0 ℱ = {∅} :=
  diagGenIter_zero closure ℱ

@[simp] theorem diagClosIter_one (ℱ : Set (Set (X × X))) : diagClosIter 1 ℱ = diagClos ℱ :=
  diagGenIter_one closure ℱ

theorem diagClosIter_two (ℱ : Set (Set (X × X))) :
    diagClosIter 2 ℱ = {R | ∃ P ∈ ℱ, ∃ Q ∈ ℱ, closure (diagComp (closure P) Q) = R} :=
  diagGenIter_two closure ℱ

theorem relFamilyLE_diagClosIter_mono (γ : Ordinal.{u})
    {ℱ 𝒢 : Set (Set (X × X))} (h : RelFamilyLE ℱ 𝒢) :
    RelFamilyLE (diagClosIter γ ℱ) (diagClosIter γ 𝒢) :=
  relFamilyLE_diagGenIter_mono (fun _ _ hAB ↦ closure_mono hAB) γ h

/-- Monotonicity and comparison inequalities for transfinite iterates. -/
theorem relFamilyLE_diagPlus_diagIter_two {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    RelFamilyLE (diagPlus ℱ) (diagIter 2 ℱ) := by
  rw [diagIter_two]; rintro _ ⟨P, hP, Q, hQ, rfl⟩
  exact ⟨diagComp P Q, ⟨P, hℱ hP, Q, hQ, rfl⟩, Subset.rfl⟩

theorem relFamilyLE_diagIter_of_le {α β : Ordinal.{u}} (hα0 : 0 < α) (hαβ : α ≤ β)
    {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    RelFamilyLE (diagIter α ℱ) (diagIter β ℱ) := by
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨diagSeqEval α S, ⟨S, fun δ hδ ↦ hS δ (hδ.trans_le hαβ), rfl⟩,
    diagGenSeqEval_mono_ord (fun _ ↦ Subset.rfl) hα0 hαβ
      fun δ hδ ↦ mem_semiNbhdDiagSet_iff.mp (hℱ (hS δ hδ))⟩

theorem relFamilyLE_diagIter_diagClosIter (β : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    RelFamilyLE (diagIter β ℱ) (diagClosIter β ℱ) := by
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨diagSeqEval β S, ⟨S, hS, rfl⟩, diagSeqEval_subset_diagClosSeqEval β S⟩

theorem relFamilyLE_diagClosIter_of_le {α β : Ordinal.{u}} (hα0 : 0 < α) (hαβ : α ≤ β)
    {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    RelFamilyLE (diagClosIter α ℱ) (diagClosIter β ℱ) := by
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨diagClosSeqEval α S, ⟨S, fun δ hδ ↦ hS δ (hδ.trans_le hαβ), rfl⟩,
    diagGenSeqEval_mono_ord (fun _ ↦ subset_closure) hα0 hαβ
      fun δ hδ ↦ mem_semiNbhdDiagSet_iff.mp (hℱ (hS δ hδ))⟩

theorem relFamilyLE_diagPlusClos_diagClosIter_two {ℱ : Set (Set (X × X))}
    (hℱ : ℱ ⊆ semiNbhdDiagSet X) : RelFamilyLE (diagPlusClos ℱ) (diagClosIter 2 ℱ) := by
  rw [diagClosIter_two]; rintro _ ⟨P, hP, Q, hQ, rfl⟩
  have hPc : closure P ∈ semiNbhdDiagSet X :=
    mem_semiNbhdDiagSet_iff.mpr ((mem_semiNbhdDiagSet_iff.mp (hℱ hP)).mono subset_closure)
  exact ⟨vertClosure (diagComp (closure P) Q),
    mem_diagPlusClos_iff.mpr ⟨closure P, hPc, Q, hQ, rfl⟩, vertClosure_subset_closure _⟩

omit [TopologicalSpace X] in
private lemma diagComp_head_diagSeqEval_shift {γ : Ordinal.{u}} (hγ : 1 ≤ γ)
    (S : Ordinal.{u} → Set (X × X)) :
    diagComp (S 0) (diagSeqEval γ (fun δ ↦ S (1 + δ))) ⊆ diagSeqEval (1 + γ) S := by
  induction γ using Ordinal.limitRecOn with
  | zero => exact (not_lt_of_ge hγ zero_lt_one).elim
  | add_one β ih =>
    by_cases hβ : β = 0
    · subst hβ
      simp only [zero_add, add_zero, one_add_one_eq_two, diagSeqEval_one, diagSeqEval_two]
      exact Subset.rfl
    · have h1β : (1 : Ordinal.{u}) ≤ β := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hβ)
      rw [diagSeqEval_add_one_of_ne_zero hβ, ← add_assoc, diagSeqEval_add_one_of_ne_zero
        (ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)), ← diagComp_assoc]
      exact diagComp_mono (ih h1β) Subset.rfl
  | limit β hlim ih =>
    rw [diagSeqEval_of_isSuccLimit hlim,
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hlim),
      diagSeqEval_of_isSuccLimit hlim]
    rintro ⟨x, y⟩ hp; obtain ⟨z, hxz, hzy⟩ := mem_diagComp_iff.mp hp
    obtain ⟨⟨α, hα⟩, hzyα⟩ := mem_iUnion.mp hzy
    by_cases hα0 : α = 0
    · subst hα0; simp at hzyα
    · have h1α : 1 + α < β := by
        rcases Ordinal.eq_natCast_or_omega0_le α with ⟨n, rfl⟩ | hinf
        · rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm 1 n]; exact hlim.add_one_lt hα
        · rwa [Ordinal.one_add_of_omega0_le hinf]
      exact mem_iUnion.mpr ⟨⟨1 + α, h1α⟩, ih α hα (Order.one_le_iff_pos.mpr
        (pos_iff_ne_zero.mpr hα0)) (mem_diagComp_iff.mpr ⟨z, hxz, hzyα⟩)⟩

theorem relFamilyLE_diagPlus_diagIter_iter {α β : Ordinal.{u}} (hα : 1 < α) (hαβ : α < β)
    {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    RelFamilyLE (diagPlus (diagIter α ℱ)) (diagIter β ℱ) := by
  rintro _ ⟨S, hS, rfl⟩
  have h1α : 1 + α ≤ β := by
    rcases lt_or_ge α Ordinal.omega0 with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm 1 n]; exact Order.add_one_le_of_lt hαβ
    · rw [Ordinal.one_add_of_omega0_le hinf]; exact le_of_lt hαβ
  refine ⟨diagComp (S 0) (diagSeqEval α (fun δ ↦ S (1 + δ))),
    ⟨S 0, hℱ (hS 0 (zero_lt_one.trans (hα.trans hαβ))), diagSeqEval α (fun δ ↦ S (1 + δ)),
      ⟨_, fun δ hδ ↦ hS (1 + δ) ((add_lt_add_right hδ 1).trans_le h1α), rfl⟩, rfl⟩,
    (diagComp_head_diagSeqEval_shift (le_of_lt hα) S).trans (diagGenSeqEval_mono_ord
      (fun _ ↦ Subset.rfl) (lt_of_lt_of_le zero_lt_one le_self_add) h1α
      fun δ hδ ↦ mem_semiNbhdDiagSet_iff.mp (hℱ (hS δ hδ)))⟩

/-- Subspace restriction refinement inequalities for all six operators. -/
theorem relFamilyLE_diagVert_diagFamilyRestrict (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagVert (diagFamilyRestrict ℱ Y)) (diagFamilyRestrict (diagVert ℱ) Y) := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  exact ⟨vertClosure (diagRestrict P Y), ⟨diagRestrict P Y, ⟨P, hP, rfl⟩, rfl⟩, fun ⟨x, y⟩ hxy ↦
    mem_diagRestrict_iff.mpr (mem_vertClosure_iff.mpr
      (continuous_subtype_val.closure_preimage_subset _
        (by simpa [mem_vertClosure_iff, diagSlice_diagRestrict] using hxy)))⟩

theorem relFamilyLE_diagClos_diagFamilyRestrict (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagClos (diagFamilyRestrict ℱ Y)) (diagFamilyRestrict (diagClos ℱ) Y) := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  exact ⟨closure (diagRestrict P Y), ⟨diagRestrict P Y, ⟨P, hP, rfl⟩, rfl⟩,
    (continuous_subtype_val.prodMap continuous_subtype_val).closure_preimage_subset P⟩

theorem relFamilyLE_diagPlus_diagFamilyRestrict (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagPlus (diagFamilyRestrict ℱ Y)) (diagFamilyRestrict (diagPlus ℱ) Y) := by
  rintro _ ⟨_, ⟨Q, hQ, P, hP, rfl⟩, rfl⟩
  exact ⟨diagComp (diagRestrict Q Y) (diagRestrict P Y),
    ⟨diagRestrict Q Y,
      mem_semiNbhdDiagSet_iff.mpr ((mem_semiNbhdDiagSet_iff.mp hQ).diagRestrict Y),
      diagRestrict P Y, ⟨P, hP, rfl⟩, rfl⟩, diagRestrict_diagComp_subset Q P Y⟩

theorem relFamilyLE_diagPlusClos_diagFamilyRestrict (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagPlusClos (diagFamilyRestrict ℱ Y))
      (diagFamilyRestrict (diagPlusClos ℱ) Y) := by
  rw [diagPlusClos_def]
  exact (relFamilyLE_diagVert_mono (relFamilyLE_diagPlus_diagFamilyRestrict ℱ Y)).trans
    (relFamilyLE_diagVert_diagFamilyRestrict (diagPlus ℱ) Y)

omit [TopologicalSpace X] in
private lemma diagGenSeqEval_diagRestrict_subset {clX : Set (X × X) → Set (X × X)}
    {Y : Set X} {clY : Set (Y × Y) → Set (Y × Y)}
    (hcl : ∀ A, clY (diagRestrict A Y) ⊆ diagRestrict (clX A) Y)
    (hclm : Monotone clY) (γ : Ordinal.{u}) (S : Ordinal.{u} → Set (X × X)) :
    diagGenSeqEval clY γ (fun α ↦ diagRestrict (S α) Y) ⊆
      diagRestrict (diagGenSeqEval clX γ S) Y := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp [diagGenSeqEval_zero, diagRestrict_def]
  | add_one β ih =>
    by_cases hβ : β = 0
    · subst hβ; rw [zero_add, diagGenSeqEval_one, diagGenSeqEval_one]; exact hcl (S 0)
    · rw [diagGenSeqEval_add_one_of_ne_zero clY hβ, diagGenSeqEval_add_one_of_ne_zero clX hβ]
      exact (hclm ((diagComp_mono ih Subset.rfl).trans
        (diagRestrict_diagComp_subset _ _ Y))).trans (hcl _)
  | limit β hlim ih =>
    rw [diagGenSeqEval_of_isSuccLimit clY hlim, diagGenSeqEval_of_isSuccLimit clX hlim]
    refine (hclm ?_).trans (hcl _); intro p hp; obtain ⟨⟨α, hα⟩, hpα⟩ := mem_iUnion.mp hp
    exact mem_diagRestrict_iff.mpr
      (mem_iUnion.mpr ⟨⟨α, hα⟩, mem_diagRestrict_iff.mp (ih α hα hpα)⟩)

omit [TopologicalSpace X] in
theorem relFamilyLE_diagIter_diagFamilyRestrict (γ : Ordinal.{u})
    (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagIter γ (diagFamilyRestrict ℱ Y)) (diagFamilyRestrict (diagIter γ ℱ) Y) := by
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  exact ⟨diagSeqEval γ (fun α ↦ diagRestrict (S α) Y),
    ⟨_, fun α hα ↦ ⟨S α, hS α hα, rfl⟩, rfl⟩,
    diagGenSeqEval_diagRestrict_subset (fun _ ↦ Subset.rfl) monotone_id γ S⟩

theorem relFamilyLE_diagClosIter_diagFamilyRestrict (γ : Ordinal.{u})
    (ℱ : Set (Set (X × X))) (Y : Set X) :
    RelFamilyLE (diagClosIter γ (diagFamilyRestrict ℱ Y))
      (diagFamilyRestrict (diagClosIter γ ℱ) Y) := by
  have hcont : Continuous (Prod.map (Subtype.val : Y → X) (Subtype.val : Y → X)) :=
    continuous_subtype_val.prodMap continuous_subtype_val
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  exact ⟨diagClosSeqEval γ (fun α ↦ diagRestrict (S α) Y),
    ⟨_, fun α hα ↦ ⟨S α, hS α hα, rfl⟩, rfl⟩,
    diagGenSeqEval_diagRestrict_subset (fun A ↦ hcont.closure_preimage_subset A)
      (fun _ _ hAB ↦ closure_mono hAB) γ S⟩

private def diagExtend (clopen : Bool) (U : Set X) (Q : Set (U × U)) : Set (X × X) :=
  {p : X × X | ∃ hx : p.1 ∈ U, ∃ hy : p.2 ∈ U, (⟨p.1, hx⟩, ⟨p.2, hy⟩) ∈ Q} ∪
    {p : X × X | p.1 ∉ U ∧ (clopen → p.2 ∉ U)}

omit [TopologicalSpace X] in
private lemma diagRestrict_diagExtend (clopen : Bool) (U : Set X) (Q : Set (U × U)) :
    diagRestrict (diagExtend clopen U Q) U = Q := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp [diagExtend, hx, hy]

private lemma isSemiNbhdDiag_diagExtend {clopen : Bool} {U : Set X}
    (hU : if clopen then IsClopen U else IsOpen U) {Q : Set (U × U)} (hQ : IsSemiNbhdDiag Q) :
    IsSemiNbhdDiag (diagExtend clopen U Q) := by
  have hUo : IsOpen U := by split_ifs at hU <;> first | exact hU.2 | exact hU
  rw [isSemiNbhdDiag_iff_mem_nhds] at hQ ⊢; intro x
  by_cases hx : x ∈ U
  · obtain ⟨V, hV, hVQ⟩ := mem_comap.mp (nhds_induced Subtype.val ⟨x, hx⟩ ▸ hQ ⟨x, hx⟩)
    exact Filter.mem_of_superset (inter_mem hV (hUo.mem_nhds hx)) fun y ⟨hyV, hyU⟩ ↦
      mem_diagSlice_iff.mpr (Or.inl ⟨hx, hyU, mem_diagSlice_iff.mp (hVQ hyV)⟩)
  · cases clopen
    · convert univ_mem using 1; ext y; simp [diagExtend, hx]
    · simp only [ite_true] at hU
      exact Filter.mem_of_superset (hU.1.isOpen_compl.mem_nhds hx) fun y hyn ↦
        mem_diagSlice_iff.mpr (Or.inr ⟨hx, fun _ ↦ hyn⟩)

private lemma diagRestrict_closure_open {U : Set X} (hU : IsOpen U) (A : Set (X × X)) :
    diagRestrict (closure A) U = closure (diagRestrict A U) := by
  have hopen := hU.isOpenEmbedding_subtypeVal.prodMap hU.isOpenEmbedding_subtypeVal
  rw [diagRestrict_def, hopen.isInducing.closure_eq_preimage_closure_image, image_diagRestrict]
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp only [mem_preimage, Prod.map_apply, mem_closure_iff]
  exact ⟨fun h W hW hxy ↦ by
      obtain ⟨z, hzW, hzA⟩ := h (W ∩ U ×ˢ U) (hW.inter (hU.prod hU)) ⟨hxy, hx, hy⟩
      exact ⟨z, hzW.1, hzA, hzW.2⟩,
    fun h W hW hxy ↦ by obtain ⟨z, hzW, hzAU⟩ := h W hW hxy; exact ⟨z, hzW, hzAU.1⟩⟩

omit [TopologicalSpace X] in
private lemma diagGenSeqEval_diagExtend_eq {clopen : Bool} {clX : Set (X × X) → Set (X × X)}
    {U : Set X} {clU : Set (U × U) → Set (U × U)}
    (hcl : ∀ A, diagRestrict (clX A) U = clU (diagRestrict A U))
    (hcl0 : clopen = false → clX = id) (γ : Ordinal.{u}) (T : Ordinal.{u} → Set (U × U)) :
    diagRestrict (diagGenSeqEval clX γ (fun α ↦ diagExtend clopen U (T α))) U =
      diagGenSeqEval clU γ T := by
  have hinv_ext : ∀ Q x, x ∈ U → ∀ z, (x, z) ∈ diagExtend clopen U Q → z ∈ U :=
    fun Q x hx z h ↦ h.elim (fun ⟨_, hzU, _⟩ ↦ hzU) (fun ⟨hxn, _⟩ ↦ absurd hx hxn)
  have hinv_all : clopen = false → ∀ δ x, x ∈ U → ∀ z,
      (x, z) ∈ diagGenSeqEval clX δ (fun α ↦ diagExtend clopen U (T α)) → z ∈ U := by
    intro h0; have hclX : clX = id := hcl0 h0; subst hclX
    intro δ; induction δ using Ordinal.limitRecOn with
    | zero => intro x _ z hz; simp [diagGenSeqEval_zero] at hz
    | add_one β ih =>
      by_cases hβ : β = 0
      · subst hβ; rw [zero_add, diagGenSeqEval_one]; exact hinv_ext (T 0)
      · rw [diagGenSeqEval_add_one_of_ne_zero id hβ]; intro x hx z hz
        obtain ⟨w, hxw, hwz⟩ := mem_diagComp_iff.mp hz
        exact hinv_ext (T β) w (ih x hx w hxw) z hwz
    | limit β hlim ih =>
      rw [diagGenSeqEval_of_isSuccLimit id hlim]; intro x hx z hz
      obtain ⟨⟨α, hα⟩, hxzα⟩ := mem_iUnion.mp hz; exact ih α hα x hx z hxzα
  induction γ using Ordinal.limitRecOn with
  | zero => ext p; simp [diagGenSeqEval_zero]
  | add_one β ih =>
    by_cases hβ : β = 0
    · subst hβ
      rw [zero_add, diagGenSeqEval_one, diagGenSeqEval_one, hcl, diagRestrict_diagExtend]
    · rw [diagGenSeqEval_add_one_of_ne_zero clX hβ, diagGenSeqEval_add_one_of_ne_zero clU hβ,
        hcl, ← ih]; congr 1
      ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp only [mem_diagRestrict_iff, mem_diagComp_iff]; constructor
      · rintro ⟨z, hxzA, ⟨hzU, _, hzyQ⟩ | ⟨hxn, hyn⟩⟩
        · exact ⟨⟨z, hzU⟩, hxzA, hzyQ⟩
        · cases clopen
          · exact absurd (hinv_all rfl β x hx z hxzA) hxn
          · exact absurd hy (hyn rfl)
      · rintro ⟨⟨z, hzU⟩, hxzA, hzyQ⟩; exact ⟨z, hxzA, Or.inl ⟨hzU, hy, hzyQ⟩⟩
  | limit β hlim ih =>
    rw [diagGenSeqEval_of_isSuccLimit clX hlim, diagGenSeqEval_of_isSuccLimit clU hlim, hcl]
    congr 1; ext p; simp only [mem_diagRestrict_iff, mem_iUnion]
    exact ⟨fun ⟨⟨α, hα⟩, hp⟩ ↦ ⟨⟨α, hα⟩, ih α hα ▸ mem_diagRestrict_iff.mpr hp⟩,
      fun ⟨⟨α, hα⟩, hp⟩ ↦ ⟨⟨α, hα⟩, mem_diagRestrict_iff.mp (ih α hα ▸ hp)⟩⟩

theorem diagFamilyRestrict_semiNbhdDiagSet_eq {U : Set X} (hU : IsOpen U) :
    diagFamilyRestrict (semiNbhdDiagSet X) U = semiNbhdDiagSet U := by
  ext Q; exact ⟨fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ mem_semiNbhdDiagSet_iff.mpr
    ((mem_semiNbhdDiagSet_iff.mp hP).diagRestrict U),
    fun hQ ↦ ⟨diagExtend false U Q, mem_semiNbhdDiagSet_iff.mpr
      (isSemiNbhdDiag_diagExtend (clopen := false) hU (mem_semiNbhdDiagSet_iff.mp hQ)),
      diagRestrict_diagExtend false U Q⟩⟩

/-- Open-subspace equivalence
$\mathsf{P}_\gamma(\mathfrak{S}(X))|_U \sim \mathsf{P}_\gamma(\mathfrak{S}(U))$. -/
theorem relFamilyEquiv_diagFamilyRestrict_diagIter_semiNbhdDiagSet
    (γ : Ordinal.{u}) {U : Set X} (hU : IsOpen U) :
    RelFamilyEquiv (diagFamilyRestrict (diagIter γ (semiNbhdDiagSet X)) U)
      (diagIter γ (semiNbhdDiagSet U)) := by
  refine ⟨?_, (diagFamilyRestrict_semiNbhdDiagSet_eq hU) ▸
    relFamilyLE_diagIter_diagFamilyRestrict γ (semiNbhdDiagSet X) U⟩
  rintro _ ⟨T, hT, rfl⟩
  refine ⟨_, ⟨_, ⟨fun α ↦ diagExtend false U (T α), fun α hα ↦ mem_semiNbhdDiagSet_iff.mpr
      (isSemiNbhdDiag_diagExtend (clopen := false) hU
        (mem_semiNbhdDiagSet_iff.mp (hT α hα))), rfl⟩, rfl⟩, ?_⟩
  dsimp only [diagSeqEval]
  rw [diagGenSeqEval_diagExtend_eq (clX := id) (clU := id) (fun _ ↦ rfl) (fun _ ↦ rfl) γ]

private lemma diagRestrict_vertClosure_open_subset {U : Set X} (hU : IsOpen U) {A : Set (X × X)}
    {R : Set (U × U)} (hslice : ∀ x : U, diagSlice A x.1 = Subtype.val '' diagSlice R x) :
    diagRestrict (vertClosure A) U ⊆ vertClosure R := fun ⟨x, y⟩ hxy ↦ by
  simp only [mem_diagRestrict_iff, mem_vertClosure_iff] at hxy ⊢
  rw [hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image]
  exact hslice x ▸ hxy

/-- Open-subspace equivalence
$\mathsf{P}^v(\mathfrak{S}(X))|_U \sim \mathsf{P}^v(\mathfrak{S}(U))$. -/
theorem relFamilyEquiv_diagFamilyRestrict_diagVert_semiNbhdDiagSet {U : Set X} (hU : IsOpen U) :
    RelFamilyEquiv (diagFamilyRestrict (diagVert (semiNbhdDiagSet X)) U)
      (diagVert (semiNbhdDiagSet U)) := by
  refine ⟨?_, (diagFamilyRestrict_semiNbhdDiagSet_eq hU) ▸
    relFamilyLE_diagVert_diagFamilyRestrict (semiNbhdDiagSet X) U⟩
  rintro _ ⟨Q, hQ, rfl⟩
  refine ⟨diagRestrict (vertClosure (diagExtend false U Q)) U,
    ⟨vertClosure (diagExtend false U Q), ⟨diagExtend false U Q, mem_semiNbhdDiagSet_iff.mp
      (isSemiNbhdDiag_diagExtend (clopen := false) hU (mem_semiNbhdDiagSet_iff.mp hQ)), rfl⟩,
      rfl⟩, diagRestrict_vertClosure_open_subset hU fun x ↦ ext fun z ↦ ?_⟩
  simp only [mem_diagSlice_iff, diagExtend, mem_union, mem_ofPred_eq, mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hz, hQxz⟩ ↦ ⟨hz, hQxz⟩) (fun ⟨hxn, _⟩ ↦ (hxn x.2).elim),
    fun ⟨hz, hQxz⟩ ↦ Or.inl ⟨x.2, hz, hQxz⟩⟩

/-- Open-subspace equivalence
$\mathsf{P}_+^c(\mathfrak{S}(X))|_U \sim \mathsf{P}_+^c(\mathfrak{S}(U))$. -/
theorem relFamilyEquiv_diagFamilyRestrict_diagPlusClos_semiNbhdDiagSet
    {U : Set X} (hU : IsOpen U) :
    RelFamilyEquiv (diagFamilyRestrict (diagPlusClos (semiNbhdDiagSet X)) U)
      (diagPlusClos (semiNbhdDiagSet U)) := by
  refine ⟨?_, (diagFamilyRestrict_semiNbhdDiagSet_eq hU) ▸
    relFamilyLE_diagPlusClos_diagFamilyRestrict (semiNbhdDiagSet X) U⟩
  rintro _ hR; obtain ⟨Q, hQ, T, hT, rfl⟩ := mem_diagPlusClos_iff.mp hR
  let Q' := diagExtend false U Q; let T' := diagExtend false U T
  refine ⟨diagRestrict (vertClosure (diagComp Q' T')) U, ⟨vertClosure (diagComp Q' T'),
    mem_diagPlusClos_iff.mpr ⟨Q', mem_semiNbhdDiagSet_iff.mp (isSemiNbhdDiag_diagExtend
        (clopen := false) hU (mem_semiNbhdDiagSet_iff.mp hQ)), T', mem_semiNbhdDiagSet_iff.mp
        (isSemiNbhdDiag_diagExtend (clopen := false) hU (mem_semiNbhdDiagSet_iff.mp hT)), rfl⟩,
      rfl⟩, diagRestrict_vertClosure_open_subset hU fun x ↦ ext fun z ↦ ?_⟩
  simp only [mem_diagSlice_iff, mem_diagComp_iff, Q', T', diagExtend, mem_union, mem_ofPred_eq,
    mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_,
    fun ⟨hz, w, hw, hxw, hwz⟩ ↦ ⟨w, Or.inl ⟨x.2, hw, hxw⟩, Or.inl ⟨hw, hz, hwz⟩⟩⟩
  exact hw1.elim (fun ⟨_, hwU, hQw⟩ ↦ hw2.elim (fun ⟨_, hzU, hTz⟩ ↦ ⟨hzU, w, hwU, hQw, hTz⟩)
    (fun ⟨hwn, _⟩ ↦ (hwn hwU).elim)) (fun ⟨hxn, _⟩ ↦ (hxn x.2).elim)

/-- Open-subspace equivalence
$\mathsf{P}_\gamma^c(\mathfrak{S}(X))|_U \sim \mathsf{P}_\gamma^c(\mathfrak{S}(U))$
for $\gamma \le 1$. -/
theorem relFamilyEquiv_diagFamilyRestrict_diagClosIter_semiNbhdDiagSet_of_le_one
    {γ : Ordinal.{u}} (hγ : γ ≤ 1) {U : Set X} (hU : IsOpen U) :
    RelFamilyEquiv (diagFamilyRestrict (diagClosIter γ (semiNbhdDiagSet X)) U)
      (diagClosIter γ (semiNbhdDiagSet U)) := by
  refine ⟨?_, (diagFamilyRestrict_semiNbhdDiagSet_eq hU) ▸
    relFamilyLE_diagClosIter_diagFamilyRestrict γ (semiNbhdDiagSet X) U⟩
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · simp only [diagClosIter_one]; rintro _ ⟨Q, hQ, rfl⟩
    refine ⟨diagRestrict (closure (diagExtend false U Q)) U, mem_diagFamilyRestrict_iff.mpr
      ⟨closure (diagExtend false U Q), mem_diagClos_iff.mpr ⟨diagExtend false U Q,
        mem_semiNbhdDiagSet_iff.mp (isSemiNbhdDiag_diagExtend (clopen := false) hU
          (mem_semiNbhdDiagSet_iff.mp hQ)), rfl⟩, rfl⟩, ?_⟩
    rw [diagRestrict_closure_open hU, diagRestrict_diagExtend]
  · have h0 : γ = 0 :=
      le_bot_iff.mp (Order.lt_add_one_iff.mp ((zero_add (1 : Ordinal.{u})).symm ▸ hlt))
    subst h0; simp only [diagClosIter_zero]; rintro _ rfl
    exact ⟨∅, ⟨∅, mem_singleton _, by ext; simp⟩, Subset.rfl⟩

/-- Clopen-subspace equivalence
$\mathsf{P}_\gamma^c(\mathfrak{S}(X))|_U \sim \mathsf{P}_\gamma^c(\mathfrak{S}(U))$. -/
theorem relFamilyEquiv_diagFamilyRestrict_diagClosIter_semiNbhdDiagSet_of_isClopen
    (γ : Ordinal.{u}) {U : Set X} (hU : IsClopen U) :
    RelFamilyEquiv (diagFamilyRestrict (diagClosIter γ (semiNbhdDiagSet X)) U)
      (diagClosIter γ (semiNbhdDiagSet U)) := by
  refine ⟨?_, (diagFamilyRestrict_semiNbhdDiagSet_eq hU.2) ▸
    relFamilyLE_diagClosIter_diagFamilyRestrict γ (semiNbhdDiagSet X) U⟩
  rintro _ ⟨T, hT, rfl⟩
  refine ⟨_, ⟨_, ⟨fun α ↦ diagExtend true U (T α), fun α hα ↦ mem_semiNbhdDiagSet_iff.mpr
      (isSemiNbhdDiag_diagExtend (clopen := true) hU
        (mem_semiNbhdDiagSet_iff.mp (hT α hα))), rfl⟩, rfl⟩, ?_⟩
  dsimp only [diagClosSeqEval]
  rw [diagGenSeqEval_diagExtend_eq (diagRestrict_closure_open hU.2) (by simp) γ]

/-- Counterexample showing that for a non-closed open subset $U \subsetneq X$,
$\mathsf{P}_2^c(\mathfrak{S}(X))|_U$ need not refine $\mathsf{P}_2^c(\mathfrak{S}(U))$. -/
theorem exists_isOpen_nonempty_not_relFamilyEquiv_diagFamilyRestrict_diagClosIter_two :
    ∃ (X : Type) (_ : TopologicalSpace X) (U : Set X),
      IsOpen U ∧ U.Nonempty ∧
      ¬ RelFamilyEquiv (diagFamilyRestrict (diagClosIter 2 (semiNbhdDiagSet X)) U)
        (diagClosIter 2 (semiNbhdDiagSet U)) := by
  let t : TopologicalSpace (Fin 3) :=
    { IsOpen := fun s ↦ s = univ ∨ (2 : Fin 3) ∉ s
      isOpen_univ := Or.inl rfl
      isOpen_inter := fun s t hs ht ↦ by
        rcases hs with rfl | hs
        · simpa using ht
        · exact Or.inr fun hp ↦ hs hp.1
      isOpen_sUnion := fun S hS ↦ by
        by_cases hu : univ ∈ S
        · exact Or.inl (Subset.antisymm (subset_univ _) (subset_sUnion_of_mem hu))
        · refine Or.inr fun h2 ↦ ?_; obtain ⟨s, hs, h2s⟩ := mem_sUnion.mp h2
          exact (hS s hs).elim (fun h ↦ hu (h ▸ hs)) (· h2s) }
  let U : Set (Fin 3) := {0, 1}
  refine ⟨Fin 3, t, U, Or.inr (by decide), ⟨0, by decide⟩, fun heq ↦ ?_⟩
  let _ := t
  have hsing : ∀ u : U, IsOpen ({u} : Set U) := fun u ↦ isOpen_induced_iff.mpr
    ⟨{u.1}, Or.inr (fun h ↦ by rcases u.2 with h0 | h1 <;> rw [mem_singleton_iff] at h <;>
      simp_all), ext fun w ↦ by simp [Subtype.ext_iff]⟩
  have hdisc : DiscreteTopology U := discreteTopology_iff_isOpen_singleton.mpr hsing
  let Δ : Set (U × U) := {p : U × U | p.1 = p.2}
  have hQmem : @IsSemiNbhdDiag U _ Δ :=
    isSemiNbhdDiag_iff.mpr fun u ↦ (interior_maximal (fun _ hw ↦ by subst hw; rfl) (hsing u)) rfl
  have hQiter : Δ ∈ diagClosIter 2 (semiNbhdDiagSet U) := by
    rw [diagClosIter_two]; refine ⟨Δ, hQmem, Δ, hQmem, ?_⟩
    have hcl : closure Δ = Δ := (isClosed_discrete _).closure_eq
    have hcomp : diagComp Δ Δ = Δ :=
      ext fun ⟨a, _⟩ ↦ ⟨fun ⟨_, haz, hzb⟩ ↦ haz.trans hzb, fun hab ↦ ⟨a, rfl, hab⟩⟩
    rw [hcl, hcomp, hcl]
  obtain ⟨_, ⟨R, hR, rfl⟩, hRQ⟩ := heq.1 _ hQiter
  rw [diagClosIter_two] at hR; obtain ⟨P₀, hP₀, P₁, hP₁, rfl⟩ := hR
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ closure P₀ := by
    rw [mem_closure_iff]; intro W hWo h02W
    obtain ⟨A, B, _, hBo, h0A, h2B, hAB⟩ := isOpen_prod_iff.mp hWo 0 2 h02W
    exact ⟨(0, 0), hAB ⟨h0A, (hBo.elim id fun h ↦ (h h2B).elim) ▸ mem_univ 0⟩,
      (mem_semiNbhdDiagSet_iff.mp hP₀).refl 0⟩
  have h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ P₁ :=
    (isOpen_interior (s := diagSlice P₁ 2)).elim
      (fun h ↦ mem_diagSlice_iff.mp (interior_subset (h ▸ mem_univ (1 : Fin 3))))
      (fun h ↦ (h ((mem_semiNbhdDiagSet_iff.mp hP₁) 2)).elim)
  have h01 : (⟨(0 : Fin 3), by decide⟩, ⟨(1 : Fin 3), by decide⟩) ∈
      diagRestrict (closure (diagComp (closure P₀) P₁)) U :=
    mem_diagRestrict_iff.mpr (subset_closure (mem_diagComp_iff.mpr ⟨2, h02, h21⟩))
  exact absurd (congrArg Subtype.val (hRQ h01)) (by decide)

end TopologicalOperators
end PreorderAndOperators
end TopologicalSpace
