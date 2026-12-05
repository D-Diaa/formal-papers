module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Basic.PEquiv

/-!
# Pseudogroup Join-Completion Quantales and Symmetric Pseudogroups

Building on `PaperLib.Algebra.Group.InverseSemigroup`, this module constructs the universal
join-completion `CompatibleClosedDownset S` ($\mathcal{L}^\vee(S)$) of any pseudogroup $S$ as a
stably Gelfand unital involutive quantale and locale (`Order.Frame`), and realizes the symmetric
pseudogroup `InverseSemigroup.PartialPerm X` ($\mathcal{I}(X)$) of partial bijections on a type $X$
via `PEquiv`, together with concrete non-vacuity and non-tautology witnesses on $\mathbb{N}$ and
$\mathbb{Z}$.

## Main declarations

- `CompatibleClosedDownset`, `CompatibleClosedDownset.principal`,
  `CompatibleClosedDownset.instFrame`, `CompatibleClosedDownset.instMonoid`,
  `CompatibleClosedDownset.instIsInvolutiveQuantale`,
  `CompatibleClosedDownset.instIsStablyGelfandQuantale`: the join-completion $\mathcal{L}^\vee(S)$
  of a pseudogroup $S$ as a complete lattice, frame, monoid, and stably Gelfand quantale.
- `InverseSemigroup.PartialPerm`, `InverseSemigroup.PartialPerm.instInverseSemigroup`,
  `InverseSemigroup.PartialPerm.compatibleJoin`, `InverseSemigroup.PartialPerm.instPseudogroup`:
  the symmetric pseudogroup $\mathcal{I}(X)$ of partial bijections on $X$.
- `InverseSemigroup.PartialPerm.shift01`, `InverseSemigroup.PartialPerm.id0`,
  `InverseSemigroup.not_mul_star_mul_self_int`, `Quantale.principal_shift01_mem_partialUnits`,
  `Quantale.top_notMem_partialUnits`: concrete witnesses on $\mathbb{N}$ and $\mathbb{Z}$.
-/

@[expose] public section

section JoinCompletionQuantale

open InverseSemigroup

/-- The join-completion $\mathcal{L}^\vee(S)$ of a pseudogroup $S$, consisting of downward-closed
subsets $D \subseteq S$ that are closed under joins of compatible subsets. -/
@[ext] structure CompatibleClosedDownset (S : Type*) [Pseudogroup S] where
  /-- The underlying subset $D \subseteq S$. -/
  carrier : Set S
  /-- The subset $D$ is downward closed with respect to the natural partial order on $S$. -/
  down_closed' : ∀ ⦃x y : S⦄, x ≤ y → y ∈ carrier → x ∈ carrier
  /-- The subset $D$ is closed under joins of compatible subsets. -/
  sSup_mem' : ∀ ⦃X : Set S⦄, IsCompatibleSet X → X ⊆ carrier → sSup X ∈ carrier

namespace CompatibleClosedDownset

variable {S : Type*} [Pseudogroup S]

/-- `SetLike` instance on $\mathcal{L}^\vee(S)$ via the underlying subset of $S$. -/
instance instSetLike : SetLike (CompatibleClosedDownset S) S where
  coe := carrier
  coe_injective _ _ := CompatibleClosedDownset.ext

/-- Coercion of a `CompatibleClosedDownset` constructor to `Set S` returns its carrier. -/
@[simp, grind =] lemma coe_mk (c : Set S) (hd : ∀ ⦃x y : S⦄, x ≤ y → y ∈ c → x ∈ c)
    (hs : ∀ ⦃X : Set S⦄, IsCompatibleSet X → X ⊆ c → sSup X ∈ c) :
    ((⟨c, hd, hs⟩ : CompatibleClosedDownset S) : Set S) = c := rfl

/-- Membership in a `CompatibleClosedDownset` constructor is membership in its carrier. -/
@[simp, grind =] lemma mem_mk {c : Set S} {hd : ∀ ⦃x y : S⦄, x ≤ y → y ∈ c → x ∈ c}
    {hs : ∀ ⦃X : Set S⦄, IsCompatibleSet X → X ⊆ c → sSup X ∈ c} {x : S} :
    x ∈ (⟨c, hd, hs⟩ : CompatibleClosedDownset S) ↔ x ∈ c := Iff.rfl

/-- Partial order on $\mathcal{L}^\vee(S)$ given by set inclusion. -/
instance instPartialOrder : PartialOrder (CompatibleClosedDownset S) :=
  PartialOrder.ofSetLike (CompatibleClosedDownset S)

/-- A compatible closed downset `D` is downward closed in `S`. -/
lemma down_closed (D : CompatibleClosedDownset S) {x y : S} (hxy : x ≤ y) (hy : y ∈ D) : x ∈ D :=
  D.down_closed' hxy hy

/-- A compatible closed downset `D` contains the supremum of every compatible subset of `D`. -/
lemma sSup_mem (D : CompatibleClosedDownset S) {X : Set S} (hX : IsCompatibleSet X)
    (hXD : X ⊆ D) : sSup X ∈ D := D.sSup_mem' hX hXD

/-- The principal downset $\downarrow s = \{t \in S \mid t \le s\} \in \mathcal{L}^\vee(S)$ of an
element $s$ in a pseudogroup $S$. -/
def principal (s : S) : CompatibleClosedDownset S where
  carrier := Set.Iic s
  down_closed' _ _ hxy hy := hxy.trans hy
  sSup_mem' _ hX hXs := Pseudogroup.sSup_le_of_isCompatibleSet hX hXs

/-- Definitional formula for `CompatibleClosedDownset.principal s`. -/
lemma principal_def (s : S) : principal s = ⟨Set.Iic s, fun _ _ hxy hy ↦ hxy.trans hy,
    fun _ hX hXs ↦ Pseudogroup.sSup_le_of_isCompatibleSet hX hXs⟩ := rfl

/-- The underlying set of `CompatibleClosedDownset.principal s` is `Set.Iic s`. -/
@[simp] lemma coe_principal (s : S) : (principal s : Set S) = Set.Iic s := rfl

/-- Membership in `CompatibleClosedDownset.principal s` is the order relation `t ≤ s`. -/
@[simp, grind =] lemma mem_principal_iff {s t : S} : t ∈ principal s ↔ t ≤ s := Iff.rfl

/-- Every element `s : S` belongs to its own principal downset `principal s`. -/
lemma self_mem_principal (s : S) : s ∈ principal s := le_rfl

/-- The principal downset map `CompatibleClosedDownset.principal` is monotone. -/
lemma principal_mono {s t : S} (h : s ≤ t) : principal s ≤ principal t := fun _ hx ↦ hx.trans h

/-- In a pseudogroup $S$, the principal downset map reflects and preserves the natural partial
order: ${\downarrow s} \le {\downarrow t} \iff s \le t$. -/
@[simp, grind =] theorem principal_le {s t : S} : principal s ≤ principal t ↔ s ≤ t :=
  ⟨fun h ↦ h (self_mem_principal s), principal_mono⟩

/-- The principal downset map $s \mapsto {\downarrow s}$ into $\mathcal{L}^\vee(S)$ is injective. -/
theorem principal_injective : Function.Injective (principal (S := S)) :=
  fun _ _ h ↦ le_antisymm (principal_le.mp h.le) (principal_le.mp h.ge)

/-- Two principal downsets in $\mathcal{L}^\vee(S)$ are equal if and only if their generators are
equal. -/
@[simp, grind =] theorem principal_inj {s t : S} : principal s = principal t ↔ s = t :=
  principal_injective.eq_iff

/-- Infimum of a family in $\mathcal{L}^\vee(S)$, given by set intersection. -/
instance instInfSet : InfSet (CompatibleClosedDownset S) where
  sInf 𝒜 :=
    { carrier := ⋂ D ∈ 𝒜, (D : Set S)
      down_closed' := fun _ _ hxy hy ↦
        Set.mem_iInter.mpr fun D ↦ Set.mem_iInter.mpr fun hD ↦
          D.down_closed hxy (Set.mem_iInter.mp (Set.mem_iInter.mp hy D) hD)
      sSup_mem' := fun _ hX hX𝒜 ↦
        Set.mem_iInter.mpr fun D ↦ Set.mem_iInter.mpr fun hD ↦
          D.sSup_mem hX fun _ hx ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (hX𝒜 hx) D) hD }

/-- Membership in an infimum `sInf 𝒜` in $\mathcal{L}^\vee(S)$ is membership in every member of
`𝒜`. -/
@[simp, grind =] theorem mem_sInf_iff {𝒜 : Set (CompatibleClosedDownset S)} {s : S} :
    s ∈ sInf 𝒜 ↔ ∀ D ∈ 𝒜, s ∈ D := by simp only [sInf, mem_mk, Set.mem_iInter, SetLike.mem_coe]

/-- Complete lattice structure on $\mathcal{L}^\vee(S)$. -/
instance instCompleteLattice : CompleteLattice (CompatibleClosedDownset S) :=
  completeLatticeOfInf (CompatibleClosedDownset S) fun _ ↦
    ⟨fun _ hD _ hs ↦ mem_sInf_iff.mp hs _ hD, fun _ hE _ hs ↦ mem_sInf_iff.mpr fun _ hD ↦ hE hD hs⟩

/-- Every compatible closed downset is the supremum of the principal downsets of its elements. -/
lemma eq_sSup_image_principal (D : CompatibleClosedDownset S) : D = sSup (principal '' D) := by
  refine le_antisymm (fun s hs ↦ ?_) (sSup_le ?_)
  · exact (le_sSup ⟨s, hs, rfl⟩ : principal s ≤ sSup (principal '' D)) (self_mem_principal s)
  · rintro _ ⟨s, hs, rfl⟩ _ ht; exact D.down_closed ht hs

/-- Universal sup-lattice extension sending $D \in \mathcal{L}^\vee(S)$ to
$\bigsqcup_{s \in D} f(s)$ in a complete lattice $Q$. -/
def lift {Q : Type*} [CompleteLattice Q] (f : S → Q) (D : CompatibleClosedDownset S) : Q :=
  sSup (f '' D)

/-- Definitional formula for `CompatibleClosedDownset.lift f`. -/
lemma lift_def {Q : Type*} [CompleteLattice Q] (f : S → Q) :
    lift (S := S) f = fun (D : CompatibleClosedDownset S) ↦ sSup (f '' (D : Set S)) := rfl

/-- Evaluation of `CompatibleClosedDownset.lift f` on a compatible closed downset `D`. -/
@[simp, grind =] lemma lift_apply {Q : Type*} [CompleteLattice Q] (f : S → Q)
    (D : CompatibleClosedDownset S) : lift f D = sSup (f '' D) := rfl

/-- On a principal downset, `lift f` recovers `f` whenever `f` is monotone. -/
lemma lift_principal {Q : Type*} [CompleteLattice Q] {f : S → Q} (hf : Monotone f) (s : S) :
    lift f (principal s) = f s := by
  rw [lift_apply]
  exact le_antisymm (sSup_le (by rintro _ ⟨_, ht, rfl⟩; exact hf ht))
    (le_sSup ⟨s, self_mem_principal s, rfl⟩)

private lemma monotone_of_map_sSup_isCompatibleSet {Q : Type*} [CompleteLattice Q] {f : S → Q}
    (hf_compat : ∀ ⦃X : Set S⦄, IsCompatibleSet X → f (sSup X) = sSup (f '' X)) :
    Monotone f := fun x y hxy ↦ by
  have hpair : IsCompatibleSet ({x, y} : Set S) := by
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [AreCompatible.refl _, Pseudogroup.areCompatible_of_le hxy,
      (Pseudogroup.areCompatible_of_le hxy).symm, AreCompatible.refl _]
  have hlub : sSup ({x, y} : Set S) = y := le_antisymm
    (Pseudogroup.sSup_le_of_isCompatibleSet hpair
      (by rintro _ (rfl | rfl) <;> [exact hxy; exact le_rfl]))
    (Pseudogroup.le_sSup_of_isCompatibleSet hpair (Or.inr rfl))
  rw [← hlub, hf_compat hpair]
  exact le_sSup ⟨x, Or.inl rfl, rfl⟩

/-- If `f` preserves compatible joins, then `lift f` preserves arbitrary suprema. -/
lemma lift_sSup {Q : Type*} [CompleteLattice Q] {f : S → Q}
    (hf_compat : ∀ ⦃X : Set S⦄, IsCompatibleSet X → f (sSup X) = sSup (f '' X))
    (𝒜 : Set (CompatibleClosedDownset S)) :
    lift f (sSup 𝒜) = sSup (lift f '' 𝒜) := by
  have hf_mono : Monotone f := monotone_of_map_sSup_isCompatibleSet hf_compat
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨s, hs, rfl⟩
    let E : CompatibleClosedDownset S :=
      { carrier := {t : S | f t ≤ sSup (lift f '' 𝒜)}
        down_closed' := fun _ _ hxy hy ↦ (hf_mono hxy).trans hy
        sSup_mem' := fun X hX hXE ↦ by
          simp only [Set.mem_ofPred, hf_compat hX]
          exact sSup_le (by rintro _ ⟨_, hx, rfl⟩; exact hXE hx) }
    exact (sSup_le fun D hD t ht ↦
      (le_sSup ⟨t, ht, rfl⟩ : f t ≤ lift f D).trans (le_sSup ⟨D, hD, rfl⟩) : sSup 𝒜 ≤ E) hs
  · rintro _ ⟨D, hD, rfl⟩
    exact sSup_le (by rintro _ ⟨s, hs, rfl⟩; exact le_sSup ⟨s, (le_sSup hD : D ≤ sSup 𝒜) hs, rfl⟩)

/-- For any compatible subset $X$ of a pseudogroup $S$, the principal downset of $\bigvee X$ is the
supremum of the principal downsets of the elements of $X$. -/
theorem principal_sSup {X : Set S} (hX : IsCompatibleSet X) :
    principal (sSup X) = sSup (principal '' X) := by
  refine le_antisymm (fun t ht ↦ ?_)
    (sSup_le (by
      rintro _ ⟨_, hx, rfl⟩; exact principal_mono (Pseudogroup.le_sSup_of_isCompatibleSet hX hx)))
  have hX_sub : X ⊆ (sSup (principal '' X) : CompatibleClosedDownset S) :=
    fun x hx ↦ (le_sSup ⟨x, hx, rfl⟩ : principal x ≤ sSup (principal '' X)) (self_mem_principal x)
  exact (sSup (principal '' X)).down_closed ht ((sSup (principal '' X)).sSup_mem hX hX_sub)

/-- Elementwise involution $C^* = \{s \in S \mid s^* \in C\}$ on $\mathcal{L}^\vee(S)$. -/
instance instStar : Star (CompatibleClosedDownset S) where
  star C :=
    { carrier := {s : S | star s ∈ C}
      down_closed' := fun _ _ hxy hy ↦ C.down_closed (Pseudogroup.star_mono hxy) hy
      sSup_mem' := fun X hX hXC ↦ by
        simp only [Set.mem_ofPred, Pseudogroup.star_sSup_of_isCompatibleSet hX]
        exact C.sSup_mem hX.image_star (by rintro _ ⟨_, hx, rfl⟩; exact hXC hx) }

/-- Membership characterization for the involution `star C` in $\mathcal{L}^\vee(S)$. -/
@[simp, grind =] lemma star_mem_iff {C : CompatibleClosedDownset S} {s : S} :
    s ∈ star C ↔ star s ∈ C := Iff.rfl

/-- Involutive star structure on $\mathcal{L}^\vee(S)$. -/
instance instInvolutiveStar : InvolutiveStar (CompatibleClosedDownset S) where
  star_involutive C := SetLike.ext fun _ ↦ by simp only [star_mem_iff, star_star]

/-- In a pseudogroup $S$, the principal downset of $s^*$ is the involution of ${\downarrow s}$. -/
theorem principal_star (s : S) : principal (star s) = star (principal s) :=
  SetLike.ext fun _ ↦ by
    simp only [mem_principal_iff, star_mem_iff]
    exact ⟨fun h ↦ by simpa only [star_star] using Pseudogroup.star_mono h,
      fun h ↦ by simpa only [star_star] using Pseudogroup.star_mono h⟩

/-- Elementwise involution on $\mathcal{L}^\vee(S)$ is monotone. -/
lemma star_mono : Monotone (star : CompatibleClosedDownset S → CompatibleClosedDownset S) :=
  fun _ _ hCD _ hs ↦ hCD hs

/-- Elementwise involution on $\mathcal{L}^\vee(S)$ distributes over arbitrary suprema. -/
theorem star_sSup (𝒜 : Set (CompatibleClosedDownset S)) :
    star (sSup 𝒜) = ⨆ C ∈ 𝒜, star C := by
  refine le_antisymm ?_ (iSup₂_le fun _ hC ↦ star_mono (le_sSup hC))
  have hle : sSup 𝒜 ≤ star (⨆ C ∈ 𝒜, star C) :=
    sSup_le fun C hC ↦ by
      simpa only [star_star] using star_mono (le_iSup₂ (f := fun D (_ : D ∈ 𝒜) ↦ star D) C hC)
  simpa only [star_star] using star_mono hle

private lemma principal_mul_sSup_left (s : S) ⦃X : Set S⦄ (hX : IsCompatibleSet X) :
    principal (s * sSup X) = sSup ((fun t ↦ principal (s * t)) '' X) := by
  rw [Pseudogroup.mul_sSup_of_isCompatibleSet s hX,
    principal_sSup (isCompatibleSet_image_mul_left hX s), Set.image_image]

private lemma principal_sSup_mul_right (t : S) ⦃X : Set S⦄ (hX : IsCompatibleSet X) :
    principal (sSup X * t) = sSup ((fun s ↦ principal (s * t)) '' X) := by
  rw [Pseudogroup.sSup_mul_of_isCompatibleSet hX t,
    principal_sSup (isCompatibleSet_image_mul_right hX t), Set.image_image]

/-- Multiplication on $\mathcal{L}^\vee(S)$ given by
$C \cdot D = \bigsqcup_{s \in C, t \in D} {\downarrow (s t)}$. -/
instance instMul : Mul (CompatibleClosedDownset S) :=
  ⟨fun C D ↦ lift (fun s ↦ lift (fun t ↦ principal (s * t)) D) C⟩

/-- Definitional formula for multiplication in $\mathcal{L}^\vee(S)$. -/
lemma mul_def (C D : CompatibleClosedDownset S) :
    C * D = lift (fun s ↦ lift (fun t ↦ principal (s * t)) D) C := rfl

/-- Left multiplication by a principal downset `principal s` is given by `lift`. -/
lemma principal_mul_eq_lift (s : S) (D : CompatibleClosedDownset S) :
    principal s * D = lift (fun t ↦ principal (s * t)) D := by
  rw [mul_def]
  refine lift_principal (fun _ _ hs ↦ sSup_le ?_) s
  rintro _ ⟨t, htD, rfl⟩
  exact (principal_mono (Pseudogroup.mul_le_mul hs le_rfl)).trans (le_sSup ⟨t, htD, rfl⟩)

/-- The principal downset map preserves multiplication:
${\downarrow (s t)} = {\downarrow s} \cdot {\downarrow t}$. -/
theorem principal_mul (s t : S) : principal (s * t) = principal s * principal t := by
  rw [principal_mul_eq_lift]
  exact (lift_principal (fun _ _ ht ↦ principal_mono (Pseudogroup.mul_le_mul le_rfl ht)) t).symm

/-- If $s \in C$ and $t \in D$, then $s t \in C \cdot D$ in $\mathcal{L}^\vee(S)$. -/
lemma mul_mem_mul {C D : CompatibleClosedDownset S} {s t : S} (hs : s ∈ C) (ht : t ∈ D) :
    s * t ∈ C * D := by
  have h1 : principal (s * t) ≤ lift (fun t' ↦ principal (s * t')) D := le_sSup ⟨t, ht, rfl⟩
  have h2 : lift (fun t' ↦ principal (s * t')) D ≤ C * D := le_sSup ⟨s, hs, rfl⟩
  exact (h1.trans h2) (self_mem_principal (s * t))

/-- Left multiplication in $\mathcal{L}^\vee(S)$ distributes over arbitrary suprema. -/
lemma mul_sSup_distrib_downset (C : CompatibleClosedDownset S)
    (𝒜 : Set (CompatibleClosedDownset S)) : C * sSup 𝒜 = ⨆ D ∈ 𝒜, C * D := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun D hD ↦ sSup_le ?_)
  · rintro _ ⟨s, hsC, rfl⟩; dsimp only
    rw [lift_sSup (f := fun t ↦ principal (s * t)) (principal_mul_sSup_left s) 𝒜]
    refine sSup_le ?_; rintro _ ⟨D, hD, rfl⟩
    exact (le_sSup ⟨s, hsC, rfl⟩ : lift (fun t ↦ principal (s * t)) D ≤ C * D).trans
      (le_iSup₂ (f := fun D (_ : D ∈ 𝒜) ↦ C * D) D hD)
  · rintro _ ⟨s, hsC, rfl⟩
    exact (sSup_le (by
      rintro _ ⟨t, htD, rfl⟩; exact le_sSup ⟨t, (le_sSup hD : D ≤ sSup 𝒜) htD, rfl⟩) :
      lift (fun t ↦ principal (s * t)) D ≤ _).trans (le_sSup ⟨s, hsC, rfl⟩)

private lemma principal_sSup_mul (D : CompatibleClosedDownset S) ⦃X : Set S⦄
    (hX : IsCompatibleSet X) :
    principal (sSup X) * D = sSup ((fun s ↦ principal s * D) '' X) := by
  rw [principal_mul_eq_lift]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨t, htD, rfl⟩; dsimp only; rw [principal_sSup_mul_right t hX]
    refine sSup_le ?_; rintro _ ⟨s, hsX, rfl⟩
    exact (by rw [principal_mul_eq_lift]; exact le_sSup ⟨t, htD, rfl⟩ :
      principal (s * t) ≤ principal s * D).trans (le_sSup ⟨s, hsX, rfl⟩)
  · rintro _ ⟨s, hsX, rfl⟩; dsimp only; rw [principal_mul_eq_lift]
    refine sSup_le ?_; rintro _ ⟨t, htD, rfl⟩
    exact (principal_mono (Pseudogroup.mul_le_mul
      (Pseudogroup.le_sSup_of_isCompatibleSet hX hsX) le_rfl)).trans (le_sSup ⟨t, htD, rfl⟩)

/-- Right multiplication in $\mathcal{L}^\vee(S)$ distributes over arbitrary suprema. -/
lemma sSup_mul_distrib_downset (𝒜 : Set (CompatibleClosedDownset S))
    (D : CompatibleClosedDownset S) : sSup 𝒜 * D = ⨆ C ∈ 𝒜, C * D := by
  have h_eq : ∀ C : CompatibleClosedDownset S, lift (fun s ↦ principal s * D) C = C * D :=
    fun C ↦ by rw [mul_def]; simp_rw [principal_mul_eq_lift]
  rw [← h_eq (sSup 𝒜), lift_sSup (f := fun s ↦ principal s * D) (principal_sSup_mul D) 𝒜,
    ← sSup_image]
  congr 1; ext; simp only [Set.mem_image, h_eq]

/-- Every compatible closed downset `D` equals the indexed supremum of `principal s` over
`s ∈ D`. -/
lemma eq_iSup_principal (D : CompatibleClosedDownset S) :
    D = ⨆ s ∈ SetLike.coe D, principal s := D.eq_sSup_image_principal.trans sSup_image

/-- Left multiplication in $\mathcal{L}^\vee(S)$ distributes over indexed suprema. -/
lemma mul_iSup_downset {ι : Sort*} (C : CompatibleClosedDownset S)
    (f : ι → CompatibleClosedDownset S) : C * (⨆ i, f i) = ⨆ i, C * f i := by
  rw [iSup, mul_sSup_distrib_downset, iSup_range]

/-- Right multiplication in $\mathcal{L}^\vee(S)$ distributes over indexed suprema. -/
lemma iSup_mul_downset {ι : Sort*} (f : ι → CompatibleClosedDownset S)
    (D : CompatibleClosedDownset S) : (⨆ i, f i) * D = ⨆ i, f i * D := by
  rw [iSup, sSup_mul_distrib_downset, iSup_range]

/-- Semigroup structure on $\mathcal{L}^\vee(S)$. -/
instance instSemigroup : Semigroup (CompatibleClosedDownset S) where
  mul_assoc A B C := by
    rw [A.eq_iSup_principal, B.eq_iSup_principal, C.eq_iSup_principal]
    simp only [iSup_mul_downset, mul_iSup_downset, ← principal_mul, mul_assoc]

/-- Quantale instance on $\mathcal{L}^\vee(S)$. -/
instance instIsQuantale : IsQuantale (CompatibleClosedDownset S) where
  mul_sSup_distrib := mul_sSup_distrib_downset
  sSup_mul_distrib := sSup_mul_distrib_downset

/-- Sub-anti-multiplicativity $(C \cdot D)^* \le D^* \cdot C^*$ in $\mathcal{L}^\vee(S)$. -/
lemma star_mul_le (C D : CompatibleClosedDownset S) : star (C * D) ≤ star D * star C := by
  have hle : C * D ≤ star (star D * star C) := by
    refine sSup_le ?_; rintro _ ⟨s, hsC, rfl⟩
    refine sSup_le ?_; rintro _ ⟨t, htD, rfl⟩ u hu
    have hst : star (s * t) ∈ star D * star C := by
      rw [star_mul]
      exact mul_mem_mul (star_mem_iff.mpr ((star_star t).symm ▸ htD))
        (star_mem_iff.mpr ((star_star s).symm ▸ hsC))
    exact (star D * star C).down_closed (Pseudogroup.star_mono (mem_principal_iff.mp hu)) hst
  simpa only [star_star] using star_mono hle

/-- `StarMul` instance on $\mathcal{L}^\vee(S)$. -/
instance instStarMul : StarMul (CompatibleClosedDownset S) where
  star_mul C D := le_antisymm (star_mul_le C D)
    (by simpa only [star_star] using star_mono (star_mul_le (star D) (star C)))

/-- Involutive quantale structure on $\mathcal{L}^\vee(S)$. -/
instance instIsInvolutiveQuantale : IsInvolutiveQuantale (CompatibleClosedDownset S) where
  star_sSup_distrib := star_sSup

/-- Every compatible closed downset $C \in \mathcal{L}^\vee(S)$ satisfies $C \le C C^* C$. -/
theorem le_mul_star_mul (C : CompatibleClosedDownset S) : C ≤ C * star C * C := by
  intro s hs
  have hss : s * star s ∈ C * star C :=
    mul_mem_mul hs (star_mem_iff.mpr (by simpa only [star_star] using hs))
  have hsss : s * star s * s ∈ C * star C * C := mul_mem_mul hss hs
  rwa [InverseSemigroup.mul_star_mul_self s] at hsss

/-- The join-completion $\mathcal{L}^\vee(S)$ of a pseudogroup $S$ is a stably Gelfand quantale. -/
instance instIsStablyGelfandQuantale : IsStablyGelfandQuantale (CompatibleClosedDownset S) where
  le_mul_star_mul_self := le_mul_star_mul

/-- Multiplicative identity ${\downarrow 1_S}$ on $\mathcal{L}^\vee(S)$. -/
instance instOne : One (CompatibleClosedDownset S) := ⟨principal (1 : S)⟩

/-- Definitional formula for the multiplicative identity `1` in $\mathcal{L}^\vee(S)$. -/
lemma one_def : (1 : CompatibleClosedDownset S) = principal (1 : S) := rfl

/-- Monoid structure on $\mathcal{L}^\vee(S)$ with multiplicative identity ${\downarrow 1_S}$. -/
instance instMonoid : Monoid (CompatibleClosedDownset S) where
  one_mul C := by
    rw [one_def, principal_mul_eq_lift]; simp only [one_mul]; exact C.eq_sSup_image_principal.symm
  mul_one C := by
    rw [one_def, C.eq_iSup_principal]; simp only [iSup_mul_downset, ← principal_mul, mul_one]

/-- The principal downset of `1 : S` is the multiplicative identity `1` of $\mathcal{L}^\vee(S)$. -/
@[simp, grind =] theorem principal_one : principal (1 : S) = 1 := rfl

/-- An element `s : S` belongs to `1 : CompatibleClosedDownset S` if and only if `s ≤ 1`. -/
@[simp, grind =] lemma mem_one_iff {s : S} : s ∈ (1 : CompatibleClosedDownset S) ↔ s ≤ 1 := Iff.rfl

/-- The underlying subset of $1_{\mathcal{L}^\vee(S)}$ is the set of idempotents $E(S)$. -/
theorem coe_one : ((1 : CompatibleClosedDownset S) : Set S) = idempotents S :=
  Pseudogroup.idempotents_eq_Iic_one.symm

/-- Membership in the binary infimum `D₁ ⊓ D₂` in $\mathcal{L}^\vee(S)$ is membership in both
factors. -/
@[simp, grind =] lemma mem_inf_iff {D₁ D₂ : CompatibleClosedDownset S} {s : S} :
    s ∈ D₁ ⊓ D₂ ↔ s ∈ D₁ ∧ s ∈ D₂ :=
  ⟨fun hs ↦ ⟨(inf_le_left : D₁ ⊓ D₂ ≤ D₁) hs, (inf_le_right : D₁ ⊓ D₂ ≤ D₂) hs⟩,
    fun ⟨hs₁, hs₂⟩ ↦
      (le_inf (fun _ ht ↦ D₁.down_closed ht hs₁) (fun _ ht ↦ D₂.down_closed ht hs₂) :
        principal s ≤ D₁ ⊓ D₂) (self_mem_principal s)⟩

/-- Meeting a compatible join's principal downset with `D` distributes over the compatible set
`X`. -/
lemma principal_sSup_inf (D : CompatibleClosedDownset S) ⦃X : Set S⦄
    (hX : IsCompatibleSet X) :
    principal (sSup X) ⊓ D = sSup ((fun s ↦ principal s ⊓ D) '' X) := by
  refine le_antisymm (fun t ht ↦ ?_) (sSup_le fun _ ⟨x, hx, hEq⟩ ↦
    hEq ▸ inf_le_inf_right D (principal_mono (Pseudogroup.le_sSup_of_isCompatibleSet hX hx)))
  rcases mem_inf_iff.mp ht with ⟨htX, htD⟩
  rw [mem_principal_iff] at htX
  have ht_eq : t = sSup ((· * (star t * t)) '' X) := by
    rw [← Pseudogroup.sSup_mul_of_isCompatibleSet hX (star t * t), ← mul_assoc]
    exact (Pseudogroup.le_iff_eq_mul_star_self t (sSup X)).mp htX
  rw [ht_eq]
  refine (sSup ((fun s ↦ principal s ⊓ D) '' X)).sSup_mem
    (isCompatibleSet_image_mul_right hX (star t * t)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_le := Pseudogroup.mul_idempotent_le (x := x) (star_mul_self_mem_idempotents t)
  have hxt_le : x * (star t * t) ≤ t :=
    (Pseudogroup.mul_le_mul (Pseudogroup.le_sSup_of_isCompatibleSet hX hx) le_rfl).trans_eq
      (by rw [← mul_assoc, ← (Pseudogroup.le_iff_eq_mul_star_self t (sSup X)).mp htX])
  have hle : principal x ⊓ D ≤ sSup ((fun s ↦ principal s ⊓ D) '' X) := le_sSup ⟨x, hx, rfl⟩
  exact hle (mem_inf_iff.mpr ⟨hx_le, D.down_closed hxt_le htD⟩)

/-- The join-completion $\mathcal{L}^\vee(S)$ of any pseudogroup $S$ is a locale (`Order.Frame`). -/
instance instFrame : Order.Frame (CompatibleClosedDownset S) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun D 𝒜 ↦ by
        have h_lift : ∀ A : CompatibleClosedDownset S,
            lift (fun s ↦ principal s ⊓ D) A = D ⊓ A := fun A ↦ by
          refine le_antisymm (sSup_le ?_) (fun t ht ↦ ?_)
          · rintro _ ⟨s, hsA, rfl⟩ t ht
            rcases mem_inf_iff.mp ht with ⟨hts, htD⟩
            exact mem_inf_iff.mpr ⟨htD, A.down_closed hts hsA⟩
          · rcases mem_inf_iff.mp ht with ⟨htD, htA⟩
            have hle : principal t ⊓ D ≤ lift (fun s ↦ principal s ⊓ D) A := le_sSup ⟨t, htA, rfl⟩
            exact hle (mem_inf_iff.mpr ⟨self_mem_principal t, htD⟩)
        rw [← h_lift (sSup 𝒜), lift_sSup (principal_sSup_inf D) 𝒜]
        refine sSup_le ?_; rintro _ ⟨A, hA, rfl⟩; rw [h_lift A]
        exact le_iSup₂ (f := fun A (_ : A ∈ 𝒜) ↦ D ⊓ A) A hA }

end CompatibleClosedDownset

end JoinCompletionQuantale

section SymmetricPseudogroupAndWitnesses

namespace InverseSemigroup

/-- A partial bijection on a type $X$, wrapping a partial equivalence `PEquiv` under relational
composition (`PEquiv.trans`) and partial inversion (`PEquiv.symm`). -/
@[ext] structure PartialPerm (X : Type*) where
  /-- The underlying partial equivalence on $X$. -/
  toPEquiv : X ≃. X

namespace PartialPerm

variable {X : Type*}

/-- Accessing `toPEquiv` on `PartialPerm.mk f` returns `f`. -/
lemma mk_toPEquiv (f : X ≃. X) : (⟨f⟩ : PartialPerm X).toPEquiv = f := rfl

/-- Composition of partial bijections on $X$ via `PEquiv.trans`. -/
instance instMul : Mul (PartialPerm X) := ⟨fun f g ↦ ⟨f.toPEquiv.trans g.toPEquiv⟩⟩

/-- The underlying `PEquiv` of a product `f * g` is `f.toPEquiv.trans g.toPEquiv`. -/
@[simp, grind =] lemma toPEquiv_mul (f g : PartialPerm X) :
    (f * g).toPEquiv = f.toPEquiv.trans g.toPEquiv := rfl

/-- Semigroup structure on $\mathcal{I}(X)$ under composition of partial bijections. -/
instance instSemigroup : Semigroup (PartialPerm X) where
  mul_assoc f g h := PartialPerm.ext (PEquiv.trans_assoc f.toPEquiv g.toPEquiv h.toPEquiv)

/-- Partial inversion $f \mapsto f^{-1}$ on $\mathcal{I}(X)$ via `PEquiv.symm`. -/
instance instStar : Star (PartialPerm X) := ⟨fun f ↦ ⟨f.toPEquiv.symm⟩⟩

/-- The underlying `PEquiv` of `star f` is `f.toPEquiv.symm`. -/
@[simp, grind =] lemma toPEquiv_star (f : PartialPerm X) :
    (star f).toPEquiv = f.toPEquiv.symm := rfl

/-- Involutive star structure on $\mathcal{I}(X)$. -/
instance instInvolutiveStar : InvolutiveStar (PartialPerm X) where
  star_involutive f := PartialPerm.ext (PEquiv.symm_symm f.toPEquiv)

/-- Anti-multiplicative involution $(f g)^* = g^* f^*$ on $\mathcal{I}(X)$. -/
instance instStarMul : StarMul (PartialPerm X) where
  star_mul f g := PartialPerm.ext (PEquiv.symm_trans_rev f.toPEquiv g.toPEquiv)

/-- Extensionality for partial bijections in terms of graph membership. -/
lemma ext_mem_iff {f g : PartialPerm X}
    (h : ∀ x y : X, y ∈ f.toPEquiv x ↔ y ∈ g.toPEquiv x) : f = g :=
  PartialPerm.ext (PEquiv.ext fun x ↦ Option.ext fun y ↦ h x y)

/-- A partial bijection on `X` is idempotent if and only if it fixes every point in its domain. -/
lemma mem_idempotents_iff_eq {e : PartialPerm X} :
    e ∈ idempotents (PartialPerm X) ↔ ∀ x y : X, y ∈ e.toPEquiv x → y = x := by
  rw [mem_idempotents_iff]
  refine ⟨fun he x y hy ↦ ?_, fun he ↦ ext_mem_iff fun x y ↦ ⟨fun hmem ↦ ?_, fun hy ↦ ?_⟩⟩
  · have hmem : y ∈ (e * e).toPEquiv x := by rwa [he]
    rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨z, hz, hyz⟩
    obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
    exact e.toPEquiv.inj hyz hz
  · rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨z, hz, hyz⟩; rwa [he z y hyz]
  · exact (PEquiv.mem_trans _ _ _ _).mpr ⟨y, hy, he x y hy ▸ hy⟩

private lemma idempotent_mul_sub {e g : PartialPerm X}
    (he : ∀ x y, y ∈ e.toPEquiv x → y = x) (hg : ∀ x y, y ∈ g.toPEquiv x → y = x) {x y : X} :
    (∃ z, z ∈ e.toPEquiv x ∧ y ∈ g.toPEquiv z) → ∃ z, z ∈ g.toPEquiv x ∧ y ∈ e.toPEquiv z := by
  rintro ⟨z, hze, hzg⟩; obtain rfl := he x z hze; obtain rfl := hg _ y hzg; exact ⟨_, hzg, hze⟩

/-- The symmetric inverse semigroup $\mathcal{I}(X)$ of partial bijections on a type $X$. -/
instance instInverseSemigroup : InverseSemigroup (PartialPerm X) where
  mul_star_mul_self f := ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
    refine ⟨fun ⟨_, ⟨_, hw, hzw⟩, hyz⟩ ↦ f.toPEquiv.inj hzw hw ▸ hyz,
      fun hy ↦ ⟨x, ⟨y, hy, hy⟩, hy⟩⟩
  comm_of_idempotent {e g} he hg := ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_mul, PEquiv.mem_trans]
    exact ⟨idempotent_mul_sub (mem_idempotents_iff_eq.mp he) (mem_idempotents_iff_eq.mp hg),
      idempotent_mul_sub (mem_idempotents_iff_eq.mp hg) (mem_idempotents_iff_eq.mp he)⟩

/-- Partial order on $\mathcal{I}(X)$ given by graph inclusion on `PEquiv`. -/
instance instPartialOrder : PartialOrder (PartialPerm X) :=
  PartialOrder.lift toPEquiv fun _ _ ↦ PartialPerm.ext

/-- Order characterization on `PartialPerm X` by graph inclusion. -/
lemma le_iff_mem {f g : PartialPerm X} :
    f ≤ g ↔ ∀ x y : X, y ∈ f.toPEquiv x → y ∈ g.toPEquiv x := PEquiv.le_def

private lemma compatible_unique_right {U : Set (PartialPerm X)} (hU : IsCompatibleSet U)
    {f g : PartialPerm X} (hf : f ∈ U) (hg : g ∈ U) {a b₁ b₂ : X}
    (hb₁ : b₁ ∈ f.toPEquiv a) (hb₂ : b₂ ∈ g.toPEquiv a) : b₁ = b₂ :=
  (mem_idempotents_iff_eq.mp (hU hf hg).1 b₁ b₂
    ((PEquiv.mem_trans _ _ _ _).mpr ⟨a, (PEquiv.mem_iff_mem f.toPEquiv).mpr hb₁, hb₂⟩)).symm

private lemma compatible_unique_left {U : Set (PartialPerm X)} (hU : IsCompatibleSet U)
    {f g : PartialPerm X} (hf : f ∈ U) (hg : g ∈ U) {a₁ a₂ b : X}
    (ha₁ : b ∈ f.toPEquiv a₁) (ha₂ : b ∈ g.toPEquiv a₂) : a₁ = a₂ :=
  (mem_idempotents_iff_eq.mp (hU hf hg).2 a₁ a₂
    ((PEquiv.mem_trans _ _ _ _).mpr ⟨b, ha₁, (PEquiv.mem_iff_mem g.toPEquiv).mpr ha₂⟩)).symm

/-- Forward evaluation of the union of a family of partial bijections. -/
noncomputable def joinToFun (U : Set (PartialPerm X)) (a : X) : Option X :=
  have := Classical.propDecidable (∃ b, ∃ f ∈ U, b ∈ f.toPEquiv a)
  if h : ∃ b, ∃ f ∈ U, b ∈ f.toPEquiv a then some h.choose else none

/-- Inverse evaluation of the union of a family of partial bijections. -/
noncomputable def joinInvFun (U : Set (PartialPerm X)) (b : X) : Option X :=
  have := Classical.propDecidable (∃ a, ∃ f ∈ U, b ∈ f.toPEquiv a)
  if h : ∃ a, ∃ f ∈ U, b ∈ f.toPEquiv a then some h.choose else none

/-- For a compatible family `U` of partial bijections, `joinToFun U a = some b` if and only if
some `f ∈ U` maps `a` to `b`. -/
lemma joinToFun_eq_some_iff {U : Set (PartialPerm X)} (hU : IsCompatibleSet U) (a b : X) :
    joinToFun U a = some b ↔ ∃ f ∈ U, b ∈ f.toPEquiv a := by
  classical
  dsimp only [joinToFun]
  refine ⟨fun hb ↦ ?_, fun ⟨f, hfU, hfb⟩ ↦ ?_⟩
  · split_ifs at hb with h; rcases hb with ⟨⟩; exact h.choose_spec
  · have h : ∃ b', ∃ g ∈ U, b' ∈ g.toPEquiv a := ⟨b, f, hfU, hfb⟩
    simp only [h, ↓reduceDIte]
    rcases h.choose_spec with ⟨g, hgU, hgb⟩
    exact congrArg some (compatible_unique_right hU hgU hfU hgb hfb)

/-- For a compatible family $U$ of partial bijections on $X$, the inverse union map sends $b$ to
$a$ if and only if the forward union map sends $a$ to $b$. -/
lemma joinInvFun_eq_some_iff {U : Set (PartialPerm X)} (hU : IsCompatibleSet U) (a b : X) :
    joinInvFun U b = some a ↔ joinToFun U a = some b := by
  classical
  rw [joinToFun_eq_some_iff hU]; dsimp only [joinInvFun]
  refine ⟨fun ha ↦ ?_, fun ⟨f, hfU, hfa⟩ ↦ ?_⟩
  · split_ifs at ha with h; rcases ha with ⟨⟩; exact h.choose_spec
  · have h : ∃ a', ∃ g ∈ U, b ∈ g.toPEquiv a' := ⟨a, f, hfU, hfa⟩
    simp only [h, ↓reduceDIte]
    rcases h.choose_spec with ⟨g, hgU, hga⟩
    exact congrArg some (compatible_unique_left hU hgU hfU hga hfa)

/-- Compatible union partial bijection joining a compatible family $U \subseteq \mathcal{I}(X)$. -/
noncomputable def compatibleJoin {U : Set (PartialPerm X)} (hU : IsCompatibleSet U) :
    PartialPerm X :=
  ⟨{ toFun := joinToFun U, invFun := joinInvFun U, inv := joinInvFun_eq_some_iff hU }⟩

/-- Supremum operator on $\mathcal{I}(X)$ taking a compatible subset to its graph union and any
incompatible subset to the empty partial bijection. -/
noncomputable instance instSupSet : SupSet (PartialPerm X) where
  sSup U := have := Classical.propDecidable (IsCompatibleSet U)
    if hU : IsCompatibleSet U then compatibleJoin hU else ⟨⊥⟩

/-- On a compatible subset `U ⊆ PartialPerm X`, `sSup U` equals `compatibleJoin hU`. -/
lemma sSup_of_isCompatibleSet {U : Set (PartialPerm X)} (hU : IsCompatibleSet U) :
    sSup U = compatibleJoin hU := by classical simp only [sSup, hU, ↓reduceDIte]

/-- Evaluation of `(compatibleJoin hU).toPEquiv` at `a : X` equals `joinToFun U a`. -/
@[simp] lemma compatibleJoin_apply {U : Set (PartialPerm X)} (hU : IsCompatibleSet U) (a : X) :
    (compatibleJoin hU).toPEquiv a = joinToFun U a := rfl

/-- Graph membership characterization for `sSup U` when `U` is a compatible set of partial
bijections. -/
lemma mem_sSup_iff_of_isCompatibleSet {U : Set (PartialPerm X)} (hU : IsCompatibleSet U)
    (a b : X) : b ∈ (sSup U).toPEquiv a ↔ ∃ f ∈ U, b ∈ f.toPEquiv a := by
  rw [sSup_of_isCompatibleSet hU, Option.mem_def, compatibleJoin_apply, joinToFun_eq_some_iff hU]

/-- The symmetric pseudogroup $\mathcal{I}(X)$ of partial bijections on a type $X$. -/
noncomputable instance instPseudogroup : Pseudogroup (PartialPerm X) where
  le_iff_eq_mul_star_self s t := by
    rw [le_iff_mem]
    refine ⟨fun hst ↦ ext_mem_iff fun a y ↦ ?_, fun hEq a y hy ↦ ?_⟩
    · simp only [toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
      refine ⟨fun hy ↦ ⟨a, ⟨y, hst a y hy, hy⟩, hy⟩, ?_⟩
      rintro ⟨x', ⟨b, hb_ta, hb_sx'⟩, hy_sx'⟩
      obtain rfl : b = y := Option.some.inj (hb_sx'.symm.trans hy_sx')
      rwa [t.toPEquiv.inj hb_ta (hst x' b hy_sx')]
    · have hmem : y ∈ (t * star s * s).toPEquiv a := by rwa [← hEq]
      rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨x', hx', hy_sx'⟩
      rcases (PEquiv.mem_trans _ _ _ _).mp hx' with ⟨b, hb_ta, hb_symm⟩
      have hb_sx' : b ∈ s.toPEquiv x' := (PEquiv.mem_iff_mem s.toPEquiv).mp hb_symm
      rwa [← Option.some.inj (hb_sx'.symm.trans hy_sx')]
  isLUB_sSup {U} hU :=
    ⟨fun f hfU ↦ le_iff_mem.mpr fun a b hb ↦ (mem_sSup_iff_of_isCompatibleSet hU a b).mpr
        ⟨f, hfU, hb⟩,
      fun _ hg ↦ le_iff_mem.mpr fun a b hb ↦ by
        rcases (mem_sSup_iff_of_isCompatibleSet hU a b).mp hb with ⟨f, hfU, hfb⟩
        exact le_iff_mem.mp (hg hfU) a b hfb⟩
  mul_sSup_of_isCompatibleSet s {U} hU := ext_mem_iff fun a c ↦ by
    simp only [toPEquiv_mul, PEquiv.mem_trans,
      mem_sSup_iff_of_isCompatibleSet (isCompatibleSet_image_mul_left hU s),
      mem_sSup_iff_of_isCompatibleSet hU, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨b, hbs, f, hfU, hfc⟩ ↦ ⟨f, hfU, b, hbs, hfc⟩,
      fun ⟨f, hfU, b, hbs, hfc⟩ ↦ ⟨b, hbs, f, hfU, hfc⟩⟩
  sSup_mul_of_isCompatibleSet {U} hU s := ext_mem_iff fun a c ↦ by
    simp only [toPEquiv_mul, PEquiv.mem_trans,
      mem_sSup_iff_of_isCompatibleSet (isCompatibleSet_image_mul_right hU s),
      mem_sSup_iff_of_isCompatibleSet hU, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨b, ⟨f, hfU, hfb⟩, hbs⟩ ↦ ⟨f, hfU, b, hfb, hbs⟩,
      fun ⟨f, hfU, b, hfb, hbs⟩ ↦ ⟨b, ⟨f, hfU, hfb⟩, hbs⟩⟩

/-- The single-point partial bijection $\tau_{0,1} \in \mathcal{I}(\mathbb{N})$ ($0 \mapsto 1$). -/
def shift01 : PartialPerm ℕ := ⟨PEquiv.single 0 1⟩

/-- Underlying `PEquiv` of `PartialPerm.shift01`. -/
@[simp] lemma toPEquiv_shift01 : shift01.toPEquiv = PEquiv.single 0 1 := rfl

/-- The single-point partial bijection $\tau_{1,0} \in \mathcal{I}(\mathbb{N})$ ($1 \mapsto 0$). -/
def shift10 : PartialPerm ℕ := ⟨PEquiv.single 1 0⟩

/-- Underlying `PEquiv` of `PartialPerm.shift10`. -/
@[simp] lemma toPEquiv_shift10 : shift10.toPEquiv = PEquiv.single 1 0 := rfl

/-- The single-point partial identity $e_0 = \mathrm{id}_{\{0\}} \in \mathcal{I}(\mathbb{N})$. -/
def id0 : PartialPerm ℕ := ⟨PEquiv.single 0 0⟩

/-- Underlying `PEquiv` of `PartialPerm.id0`. -/
@[simp] lemma toPEquiv_id0 : id0.toPEquiv = PEquiv.single 0 0 := rfl

/-- The single-point partial identity $e_1 = \mathrm{id}_{\{1\}} \in \mathcal{I}(\mathbb{N})$. -/
def id1 : PartialPerm ℕ := ⟨PEquiv.single 1 1⟩

/-- Underlying `PEquiv` of `PartialPerm.id1`. -/
@[simp] lemma toPEquiv_id1 : id1.toPEquiv = PEquiv.single 1 1 := rfl

/-- In $\mathcal{I}(\mathbb{N})$, $\tau_{0,1} \neq \tau_{1,0}$. -/
theorem shift01_ne_shift10 : shift01 ≠ shift10 := fun h ↦ by
  have hmem : (1 : ℕ) ∈ shift10.toPEquiv 0 := h ▸ (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩
  exact absurd ((PEquiv.mem_single_iff 0 1 1 0).mp hmem).1 (by decide)

/-- In $\mathcal{I}(\mathbb{N})$, $e_0 \neq e_1$. -/
theorem id0_ne_id1 : id0 ≠ id1 := fun h ↦ by
  have hmem : (0 : ℕ) ∈ id1.toPEquiv 0 := h ▸ (PEquiv.mem_single_iff 0 0 0 0).mpr ⟨rfl, rfl⟩
  exact absurd ((PEquiv.mem_single_iff 0 1 0 1).mp hmem).1 (by decide)

/-- The symmetric pseudogroup $\mathcal{I}(\mathbb{N})$ on $\mathbb{N}$ is nontrivial. -/
instance nontrivial_nat : Nontrivial (PartialPerm ℕ) := ⟨⟨id0, id1, id0_ne_id1⟩⟩

/-- The star involution of `PartialPerm.shift01` is `PartialPerm.shift10`. -/
lemma star_shift01 : star shift01 = shift10 := PartialPerm.ext (PEquiv.symm_single 0 1)

/-- In $\mathcal{I}(\mathbb{N})$, $e_0 = \mathrm{id}_{\{0\}}$ is an idempotent. -/
theorem id0_mem_idempotents : id0 ∈ idempotents (PartialPerm ℕ) :=
  PartialPerm.ext (PEquiv.single_trans_single 0 0 0)

/-- In $\mathcal{I}(\mathbb{N})$, $e_1 = \mathrm{id}_{\{1\}}$ is an idempotent. -/
lemma id1_mem_idempotents : id1 ∈ idempotents (PartialPerm ℕ) :=
  PartialPerm.ext (PEquiv.single_trans_single 1 1 1)

/-- In $\mathcal{I}(\mathbb{N})$, $e_0$ and $e_1$ are compatible. -/
theorem areCompatible_id0_id1 : AreCompatible id0 id1 :=
  isCompatibleSet_idempotents id0_mem_idempotents id1_mem_idempotents

/-- In $\mathcal{I}(\mathbb{N})$, $\{e_0, e_1\}$ is a compatible subset. -/
theorem isCompatibleSet_id0_id1 : IsCompatibleSet ({id0, id1} : Set (PartialPerm ℕ)) :=
  isCompatibleSet_idempotents.mono
    (by rintro _ (rfl | rfl) <;> [exact id0_mem_idempotents; exact id1_mem_idempotents])

end PartialPerm

/-- The join-completion $\mathcal{L}^\vee(\mathcal{I}(\mathbb{N}))$ is nontrivial. -/
instance instNontrivialDownsetPartialPermNat :
    Nontrivial (CompatibleClosedDownset (PartialPerm ℕ)) :=
  ⟨⟨CompatibleClosedDownset.principal PartialPerm.id0,
    CompatibleClosedDownset.principal PartialPerm.id1,
    fun h ↦ PartialPerm.id0_ne_id1 (CompatibleClosedDownset.principal_injective h)⟩⟩

/-- In $\mathcal{I}(\mathbb{N})$, $\tau_{0,1}$ and $\tau_{1,0}$ are semigroup inverses. -/
theorem isSemigroupInverse_shift01_shift10 :
    IsSemigroupInverse PartialPerm.shift01 PartialPerm.shift10 :=
  PartialPerm.star_shift01 ▸ isSemigroupInverse_star PartialPerm.shift01

/-- In $\mathcal{I}(\mathbb{N})$, $\tau_{0,1}$ is not a semigroup inverse of itself. -/
theorem not_isSemigroupInverse_shift01_self :
    ¬ IsSemigroupInverse PartialPerm.shift01 PartialPerm.shift01 := fun h ↦
  PartialPerm.shift01_ne_shift10 (((isSemigroupInverse_iff_eq_star
    PartialPerm.shift01 PartialPerm.shift01).mp h).trans PartialPerm.star_shift01)

/-- In $\mathcal{I}(\mathbb{N})$, the shift $\tau_{0,1}$ is not an idempotent. -/
theorem not_mem_idempotents_shift01 : PartialPerm.shift01 ∉ idempotents (PartialPerm ℕ) := by
  rw [PartialPerm.mem_idempotents_iff_eq]
  exact fun h ↦ absurd (h 0 1 ((PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩)) (by decide)

/-- In $\mathcal{I}(\mathbb{N})$, $e_0$ and $\tau_{0,1}$ are not compatible. -/
theorem not_areCompatible_id0_shift01 : ¬ AreCompatible PartialPerm.id0 PartialPerm.shift01 := by
  rintro ⟨h, -⟩
  have hmul : star PartialPerm.id0 * PartialPerm.shift01 = PartialPerm.shift01 := by
    rw [star_eq_self_of_mem_idempotents PartialPerm.id0_mem_idempotents]
    exact PartialPerm.ext (PEquiv.single_trans_single 0 0 1)
  exact not_mem_idempotents_shift01 (hmul ▸ h)

/-- In $\mathcal{I}(\mathbb{N})$, $\{e_0, \tau_{0,1}\}$ is not a compatible subset. -/
theorem not_isCompatibleSet_id0_shift01 :
    ¬ IsCompatibleSet ({PartialPerm.id0, PartialPerm.shift01} : Set (PartialPerm ℕ)) :=
  fun h ↦ not_areCompatible_id0_shift01 (h (Or.inl rfl) (Or.inr rfl))

/-- Under multiplication and the identity involution $n^* = n$, $(\mathbb{Z}, \cdot)$ fails the
inverse semigroup identity $s s^* s = s$ (for instance at $n = 2$). -/
theorem not_mul_star_mul_self_int : ¬ ∀ n : ℤ, n * n * n = n :=
  fun h ↦ absurd (h 2) (by decide)

end InverseSemigroup

namespace Quantale

open InverseSemigroup

/-- Positive non-vacuity witness: ${\downarrow \tau_{0,1}}$ is a non-idempotent partial unit of
$\mathcal{L}^\vee(\mathcal{I}(\mathbb{N}))$. -/
theorem principal_shift01_mem_partialUnits :
    CompatibleClosedDownset.principal PartialPerm.shift01 ∈
      partialUnits (CompatibleClosedDownset (PartialPerm ℕ)) := by
  rw [mem_partialUnits_iff, ← CompatibleClosedDownset.principal_star,
    ← CompatibleClosedDownset.principal_mul, ← CompatibleClosedDownset.principal_mul,
    ← CompatibleClosedDownset.principal_one, CompatibleClosedDownset.principal_le,
    CompatibleClosedDownset.principal_le]
  exact ⟨Pseudogroup.mem_idempotents_iff_le_one.mp
      (mul_star_self_mem_idempotents PartialPerm.shift01),
    Pseudogroup.mem_idempotents_iff_le_one.mp
      (star_mul_self_mem_idempotents PartialPerm.shift01)⟩

/-- Negative non-tautology witness: $\top \in \mathcal{L}^\vee(\mathcal{I}(\mathbb{N}))$ is not a
partial unit. -/
theorem top_notMem_partialUnits :
    (⊤ : CompatibleClosedDownset (PartialPerm ℕ)) ∉
      partialUnits (CompatibleClosedDownset (PartialPerm ℕ)) := by
  rw [mem_partialUnits_iff]
  rintro ⟨h, -⟩
  have htop : ∀ x : PartialPerm ℕ, x ∈ (⊤ : CompatibleClosedDownset (PartialPerm ℕ)) :=
    fun _ ↦ CompatibleClosedDownset.mem_sInf_iff.mpr fun _ hD ↦ False.elim hD
  have hmem : PartialPerm.id0 * star PartialPerm.shift10 ∈
      (⊤ : CompatibleClosedDownset (PartialPerm ℕ)) * star ⊤ :=
    CompatibleClosedDownset.mul_mem_mul (htop _) (CompatibleClosedDownset.star_mem_iff.mpr (htop _))
  have h1 := Pseudogroup.mem_idempotents_iff_le_one.mpr
    (CompatibleClosedDownset.mem_one_iff.mp (h hmem))
  have hmul : PartialPerm.id0 * star PartialPerm.shift10 = PartialPerm.shift01 := by
    rw [← PartialPerm.star_shift01, star_star]
    exact PartialPerm.ext (PEquiv.single_trans_single 0 0 1)
  exact not_mem_idempotents_shift01 (hmul ▸ h1)

end Quantale

end SymmetricPseudogroupAndWitnesses
