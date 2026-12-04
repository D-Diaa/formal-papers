module

public import PaperLib.Geometry.Incidence.CosetGeometry.CGroup
public import Mathlib.GroupTheory.Perm.Fin

/-!
# String C-Groups and Regular Polytopes

This module defines string C-groups `(G, (ρ₀, ..., ρ_{n-1}))` whose non-adjacent generators
commute (`(ρ_i ρ_j)^2 = 1` for `|i - j| ≥ 2`), proves McMullen and Schulte's theorem that every
string C-group satisfies Tits's double-coset intersection law `SatisfiesFT` and therefore defines a
regular hypertope, and constructs an explicit benchmark witness on the symmetric group `S_3`.

## Main declarations

* `CGroup.IsString`, `CGroup.isString_iff`, `CGroup.isString_iff_mul_sq_eq_one`: the string
  condition `(ρ_i ρ_j)^2 = 1` (`Commute (C.gen i) (C.gen j)`) for `|i - j| ≥ 2`.
* `CGroup.IsString.satisfiesFT`, `CGroup.IsString.isRegularHypertope`: McMullen--Schulte's
  theorem that every string C-group satisfies `SatisfiesFT` and yields a regular hypertope.
* `symmetric3CGroup`, `symmetric3CGroup_isString`, `symmetric3CGroup_isRegularHypertope`: explicit
  rank-2 string C-group and regular hypertope witness on `Equiv.Perm (Fin 3)`.

## Source correspondence

* String C-groups and regular polytopes (`def:cg-string-cgroup-polytope`,
  `thm:string-cgroup-polytope`): `CGroup.IsString`, `CGroup.isString_iff`,
  `CGroup.isString_iff_mul_sq_eq_one`, `CGroup.IsString.satisfiesFT`,
  `CGroup.IsString.isRegularHypertope`.
-/

public section

open scoped Pointwise

namespace PaperLib.DiagramGeometry

section StringCGroup

namespace CGroup

variable {G : Type*} [Group G]

/-- A C-group `C : CGroup G (Fin n)` is a **string C-group** if generators whose indices differ
by at least `2` commute (`(ρ_i ρ_j)^2 = 1` for `|i - j| ≥ 2`). -/
@[expose] def IsString {n : ℕ} (C : CGroup G (Fin n)) : Prop :=
  ∀ i j : Fin n, i.1 + 2 ≤ j.1 → Commute (C.gen i) (C.gen j)

/-- Unfolding characterization of `C.IsString`. -/
theorem isString_iff {n : ℕ} (C : CGroup G (Fin n)) :
    C.IsString ↔ ∀ i j : Fin n, i.1 + 2 ≤ j.1 → Commute (C.gen i) (C.gen j) :=
  Iff.rfl

/-- Equivalent order-2 presentation `(ρ_i ρ_j)^2 = 1` for string C-groups (`|i - j| ≥ 2`). -/
theorem isString_iff_mul_sq_eq_one {n : ℕ} (C : CGroup G (Fin n)) :
    C.IsString ↔
      ∀ i j : Fin n, i.1 + 2 ≤ j.1 → (C.gen i * C.gen j) * (C.gen i * C.gen j) = 1 := by
  refine forall₃_congr fun i j _ ↦ ?_
  have h1 : (C.gen i * C.gen j) * (C.gen i * C.gen j) = 1 ↔
      C.gen i * C.gen j = (C.gen i * C.gen j)⁻¹ :=
    mul_eq_one_iff_eq_inv
  rw [h1, mul_inv_rev, C.inv_gen, C.inv_gen, Commute, SemiconjBy, eq_comm]

private lemma commute_parabolic_of_separated {n : ℕ} (C : CGroup G (Fin n)) (hs : C.IsString)
    {A B : Finset (Fin n)} (hsep : ∀ i ∈ A, ∀ j ∈ B, i.1 + 2 ≤ j.1)
    {a b : G} (ha : a ∈ C.parabolic (A : Set (Fin n)))
    (hb : b ∈ C.parabolic (B : Set (Fin n))) :
    Commute a b := by
  rw [C.parabolic_def] at ha hb
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hiA, rfl⟩ := hx
    induction hb using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, hjB, rfl⟩ := hy
      exact hs i j (hsep i hiA j hjB)
    | one => exact Commute.one_right _
    | mul y₁ y₂ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
    | inv y hy ih => exact ih.inv_right
  | one => exact Commute.one_left _
  | mul x₁ x₂ _ _ ih₁ ih₂ => exact ih₁.mul_left ih₂
  | inv x hx ih => exact ih.inv_left

private lemma parabolic_union_eq_mul_of_separated {n : ℕ} (C : CGroup G (Fin n)) (hs : C.IsString)
    {A B : Finset (Fin n)} (hsep : ∀ i ∈ A, ∀ j ∈ B, i.1 + 2 ≤ j.1) :
    (C.parabolic ((A ∪ B : Finset (Fin n)) : Set (Fin n)) : Set G) =
      (C.parabolic (A : Set (Fin n)) : Set G) * C.parabolic (B : Set (Fin n)) := by
  let M : Subgroup G :=
    { carrier := (C.parabolic (A : Set (Fin n)) : Set G) * C.parabolic (B : Set (Fin n))
      one_mem' := ⟨1, (C.parabolic _).one_mem, 1, (C.parabolic _).one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, (C.parabolic _).mul_mem ha₁ ha₂, b₁ * b₂,
          (C.parabolic _).mul_mem hb₁ hb₂, ?_⟩
        have hcomm := (commute_parabolic_of_separated C hs hsep ha₂ hb₁).symm
        rw [mul_assoc, ← mul_assoc b₁ a₂ b₂, hcomm, mul_assoc a₂ b₁ b₂, ← mul_assoc a₁ a₂ (b₁ * b₂)]
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, (C.parabolic _).inv_mem ha, b⁻¹, (C.parabolic _).inv_mem hb, ?_⟩
        rw [mul_inv_rev, (commute_parabolic_of_separated C hs hsep
          ((C.parabolic _).inv_mem ha) ((C.parabolic _).inv_mem hb)).symm] }
  have hle : C.parabolic ((A ∪ B : Finset (Fin n)) : Set (Fin n)) ≤ M := by
    rw [C.parabolic_def, Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hk) with hkA | hkB
    · exact ⟨C.gen k, C.gen_mem_parabolic hkA, 1, (C.parabolic _).one_mem, mul_one _⟩
    · exact ⟨1, (C.parabolic _).one_mem, C.gen k, C.gen_mem_parabolic hkB, one_mul _⟩
  refine Set.Subset.antisymm (fun x hx ↦ hle hx) ?_
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact (C.parabolic ((A ∪ B : Finset (Fin n)) : Set (Fin n))).mul_mem
    (C.parabolic_mono Finset.subset_union_left ha)
    (C.parabolic_mono Finset.subset_union_right hb)

private lemma mul_parabolic_commute_of_separated {n : ℕ} (C : CGroup G (Fin n)) (hs : C.IsString)
    {A B : Finset (Fin n)} (hsep : ∀ i ∈ A, ∀ j ∈ B, i.1 + 2 ≤ j.1) :
    (C.parabolic (A : Set (Fin n)) : Set G) * C.parabolic (B : Set (Fin n)) =
      (C.parabolic (B : Set (Fin n)) : Set G) * C.parabolic (A : Set (Fin n)) := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦
      ⟨b, hb, a, ha, hab ▸ (commute_parabolic_of_separated C hs hsep ha hb).symm⟩,
    fun ⟨b, hb, a, ha, hba⟩ ↦
      ⟨a, ha, b, hb, hba ▸ commute_parabolic_of_separated C hs hsep ha hb⟩⟩

/-- Every string C-group acts flag-transitively on its coset geometry. -/
theorem IsString.isFlagTransitive {n : ℕ} {C : CGroup G (Fin n)} (hs : C.IsString) :
    C.toCosetGeometry.IsFlagTransitive := by
  classical
  rw [CosetGeometry.isFlagTransitive_iff_forall_type_flag]
  intro J F hF htype
  have hfin : J.Finite := Set.toFinite J
  have hcard : ∀ (k : ℕ) (S : Finset (Fin n)) (E : Set C.toCosetGeometry.Element),
      S.card = k → C.toCosetGeometry.toIncidenceGeometry.IsFlag E →
      C.toCosetGeometry.toIncidenceGeometry.type '' E = (S : Set (Fin n)) →
      ∃ g : G, C.toCosetGeometry.leftActionHom g '' C.toCosetGeometry.baseFlag (S : Set (Fin n)) =
        E := by
    intro k
    induction k with
    | zero =>
      intro S E hScard _ hEtype
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hSempty
      have hEempty : E = ∅ := by
        rw [Finset.coe_empty, Set.image_eq_empty] at hEtype
        exact hEtype
      subst hEempty
      refine ⟨1, ?_⟩
      ext x
      simp [CosetGeometry.mem_baseFlag_iff]
    | succ k ih =>
      intro S E hScard hE hEtype
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m : Fin n := S.max' hSne
      have hmS : m ∈ S := S.max'_mem hSne
      set S' : Finset (Fin n) := S.erase m
      have hS'card : S'.card = k := by
        rw [Finset.card_erase_of_mem hmS, hScard]
        omega
      set E' : Set C.toCosetGeometry.Element := {x ∈ E | x.1 ∈ S'}
      have hE'sub : E' ⊆ E := fun _ hx ↦ hx.1
      have hE'flag : C.toCosetGeometry.toIncidenceGeometry.IsFlag E' := hE.subset hE'sub
      have hE'type : C.toCosetGeometry.toIncidenceGeometry.type '' E' = (S' : Set (Fin n)) := by
        ext i
        simp only [Set.mem_image, Finset.mem_coe, E', Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, ⟨_, hxS'⟩, rfl⟩
          exact hxS'
        · intro hiS'
          have hiS : i ∈ (S : Set (Fin n)) := Finset.erase_subset m S hiS'
          rw [← hEtype] at hiS
          obtain ⟨x, hxE, hxi⟩ := hiS
          have hx1 : x.1 = i := hxi
          exact ⟨x, ⟨hxE, hx1.symm ▸ hiS'⟩, hxi⟩
      obtain ⟨g₀, hg₀⟩ := ih S' E' hS'card hE'flag hE'type
      have hm_img : m ∈ C.toCosetGeometry.toIncidenceGeometry.type '' E := by
        rw [hEtype]
        exact hmS
      obtain ⟨xm, hxmE, hxm_type⟩ := hm_img
      rcases xm with ⟨m', qm⟩
      have hm'_eq : m' = m := hxm_type
      subst hm'_eq
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qm
      have hE_eq : E = insert ⟨m, (b : G ⧸ C.toCosetGeometry.parabolic m)⟩ E' := by
        ext x
        simp only [Set.mem_insert_iff, E', Set.mem_ofPred_eq]
        constructor
        · intro hxE
          have hxS : x.1 ∈ S := by
            have : C.toCosetGeometry.toIncidenceGeometry.type x ∈ (S : Set (Fin n)) :=
              hEtype ▸ Set.mem_image_of_mem _ hxE
            exact this
          by_cases hxm : x.1 = m
          · left
            exact hE.injOn_type hxE hxmE hxm
          · right
            exact ⟨hxE, Finset.mem_erase.mpr ⟨hxm, hxS⟩⟩
        · rintro (rfl | ⟨hxE, _⟩)
          · exact hxmE
          · exact hxE
      have hbase_eq :
          C.toCosetGeometry.baseFlag (S : Set (Fin n)) =
            insert ⟨m, ((1 : G) : G ⧸ C.toCosetGeometry.parabolic m)⟩
              (C.toCosetGeometry.baseFlag (S' : Set (Fin n))) := by
        ext ⟨i, q⟩
        simp only [CosetGeometry.mem_baseFlag_iff, Set.mem_insert_iff, Finset.mem_coe, S',
          Finset.mem_erase]
        constructor
        · rintro ⟨hiS, hq1⟩
          by_cases him : i = m
          · subst him
            exact Or.inl (Sigma.ext rfl (heq_of_eq hq1))
          · exact Or.inr ⟨⟨him, hiS⟩, hq1⟩
        · rintro (hEq | ⟨⟨_, hiS⟩, hq1⟩)
          · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hEq
            exact ⟨hmS, eq_of_heq hq⟩
          · exact ⟨hiS, hq1⟩
      by_cases hS'ne : S'.Nonempty
      · set p : Fin n := S'.max' hS'ne
        have hpS' : p ∈ S' := S'.max'_mem hS'ne
        have hpm : p.1 < m.1 := by
          have hpS : p ∈ S := Finset.erase_subset m S hpS'
          have hle : p.1 ≤ m.1 := S.le_max' p hpS
          have hne : p ≠ m := (Finset.mem_erase.mp hpS').1
          omega
        have hgp_mem :
            (⟨p, (g₀ : G ⧸ C.toCosetGeometry.parabolic p)⟩ : C.toCosetGeometry.Element) ∈ E := by
          apply hE'sub
          rw [← hg₀]
          refine ⟨⟨p, ((1 : G) : G ⧸ C.toCosetGeometry.parabolic p)⟩, ⟨hpS', rfl⟩, ?_⟩
          rw [CosetGeometry.leftActionHom_apply]
          exact Sigma.ext rfl (heq_of_eq (by
            change ((g₀ * 1 : G) : G ⧸ C.toCosetGeometry.parabolic p) = _
            rw [mul_one]))
        have hinc :
            C.toCosetGeometry.toIncidenceGeometry.inc
              ⟨p, (g₀ : G ⧸ C.toCosetGeometry.parabolic p)⟩
              ⟨m, (b : G ⧸ C.toCosetGeometry.parabolic m)⟩ := by
          rcases eq_or_ne
            (⟨p, (g₀ : G ⧸ C.toCosetGeometry.parabolic p)⟩ : C.toCosetGeometry.Element)
            ⟨m, (b : G ⧸ C.toCosetGeometry.parabolic m)⟩ with heq | hne
          · exact heq ▸ C.toCosetGeometry.toIncidenceGeometry.inc_refl _
          · exact hE hgp_mem hxmE hne
        rw [CosetGeometry.toIncidenceGeometry_inc_mk_iff, C.toCosetGeometry_parabolic,
          C.toCosetGeometry_parabolic] at hinc
        set A_lt : Finset (Fin n) := Finset.univ.filter fun z : Fin n ↦ z.1 < p.1
        set B_gt : Finset (Fin n) := Finset.univ.filter fun z : Fin n ↦ p.1 < z.1
        have hsep : ∀ u ∈ A_lt, ∀ v ∈ B_gt, u.1 + 2 ≤ v.1 := by
          intro u hu v hv
          have hu1 := (Finset.mem_filter.mp hu).2
          have hv1 := (Finset.mem_filter.mp hv).2
          omega
        have hcompl_eq :
            (({p}ᶜ : Set (Fin n))) = ((A_lt ∪ B_gt : Finset (Fin n)) : Set (Fin n)) := by
          ext z
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Finset.coe_union, Set.mem_union,
            Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A_lt, B_gt]
          constructor
          · intro hne
            rcases lt_trichotomy z.1 p.1 with hlt | heq | hgt
            · exact Or.inl hlt
            · exact absurd (Fin.ext heq) hne
            · exact Or.inr hgt
          · rintro (hlt | hgt) hEq
            · subst hEq; omega
            · subst hEq; omega
        obtain ⟨x₁, hx₁, k, hk, hmul⟩ := hinc
        rw [hcompl_eq, parabolic_union_eq_mul_of_separated C hs hsep,
          mul_parabolic_commute_of_separated C hs hsep] at hx₁
        obtain ⟨h, hh, u, hu, rfl⟩ := hx₁
        have hu_m : u ∈ C.parabolic {m}ᶜ := by
          refine C.parabolic_mono (fun z hz ↦ ?_) hu
          have hz1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
          intro hzm
          have hzm' : z = m := hzm
          subst hzm'
          omega
        have hh_S' : h ∈ C.toCosetGeometry.subParabolic (S' : Set (Fin n)) := by
          rw [C.subParabolic_toCosetGeometry]
          refine C.parabolic_mono (fun z hz ↦ ?_) hh
          have hz1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
          intro hzS'
          have hle : z.1 ≤ p.1 := S'.le_max' z hzS'
          omega
        refine ⟨g₀ * h, ?_⟩
        rw [hbase_eq, Set.image_insert_eq, hE_eq]
        congr 1
        · rw [CosetGeometry.leftActionHom_apply]
          refine Sigma.ext rfl (heq_of_eq ?_)
          change (((g₀ * h) * 1 : G) : G ⧸ C.toCosetGeometry.parabolic m) =
            (b : G ⧸ C.toCosetGeometry.parabolic m)
          rw [mul_one, QuotientGroup.eq, C.toCosetGeometry_parabolic]
          have hinv : (g₀ * h)⁻¹ * b = u * k := by
            have h1 : g₀⁻¹ * b = h * u * k := hmul.symm
            calc (g₀ * h)⁻¹ * b = h⁻¹ * (g₀⁻¹ * b) := by rw [mul_inv_rev, mul_assoc]
              _ = h⁻¹ * (h * u * k) := by rw [h1]
              _ = (h⁻¹ * h) * (u * k) := by simp [mul_assoc]
              _ = u * k := by simp
          rw [hinv]
          exact (C.parabolic {m}ᶜ).mul_mem hu_m hk
        · rw [← hg₀]
          ext y
          simp only [Set.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x, hx, ?_⟩
            rcases x with ⟨i, q⟩
            have hxi := (C.toCosetGeometry.mem_baseFlag_iff.mp hx)
            have hq1 : q = ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) := hxi.2
            rw [CosetGeometry.leftActionHom_apply, CosetGeometry.leftActionHom_apply]
            refine Sigma.ext rfl (heq_of_eq ?_)
            change g₀ • q = (g₀ * h) • q
            rw [hq1, mul_smul]
            have hh_i : h ∈ C.toCosetGeometry.parabolic i :=
              (C.toCosetGeometry.mem_subParabolic_iff.mp hh_S') i hxi.1
            have h1 : h • ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) =
                ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) := by
              change ((h * 1 : G) : G ⧸ C.toCosetGeometry.parabolic i) = _
              rw [mul_one]
              exact CosetGeometry.mk_eq_one_iff.mpr hh_i
            rw [h1]
          · rintro ⟨x, hx, rfl⟩
            refine ⟨x, hx, ?_⟩
            rcases x with ⟨i, q⟩
            have hxi := (C.toCosetGeometry.mem_baseFlag_iff.mp hx)
            have hq1 : q = ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) := hxi.2
            rw [CosetGeometry.leftActionHom_apply, CosetGeometry.leftActionHom_apply]
            refine Sigma.ext rfl (heq_of_eq ?_)
            change (g₀ * h) • q = g₀ • q
            rw [hq1, mul_smul]
            have hh_i : h ∈ C.toCosetGeometry.parabolic i :=
              (C.toCosetGeometry.mem_subParabolic_iff.mp hh_S') i hxi.1
            have h1 : h • ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) =
                ((1 : G) : G ⧸ C.toCosetGeometry.parabolic i) := by
              change ((h * 1 : G) : G ⧸ C.toCosetGeometry.parabolic i) = _
              rw [mul_one]
              exact CosetGeometry.mk_eq_one_iff.mpr hh_i
            rw [h1]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        have hE'empty : E' = ∅ := by
          rw [hS'ne, Finset.coe_empty, Set.image_eq_empty] at hE'type
          exact hE'type
        refine ⟨b, ?_⟩
        rw [hbase_eq, hS'ne, Finset.coe_empty, hE_eq, hE'empty]
        have hbase_empty : C.toCosetGeometry.baseFlag (∅ : Set (Fin n)) = ∅ := by
          ext x
          simp [CosetGeometry.mem_baseFlag_iff]
        rw [hbase_empty, Set.image_insert_eq, Set.image_empty]
        congr 1
        rw [CosetGeometry.leftActionHom_apply]
        exact Sigma.ext rfl (heq_of_eq (by
          change ((b * 1 : G) : G ⧸ C.toCosetGeometry.parabolic m) = _
          rw [mul_one]))
  simpa only [Set.Finite.coe_toFinset] using
    hcard hfin.toFinset.card hfin.toFinset F rfl hF
      (by simpa only [Set.Finite.coe_toFinset] using htype)

/-- Every string C-group satisfies Tits's double-coset intersection law `SatisfiesFT`
(`thm:string-cgroup-polytope`(1)). -/
theorem IsString.satisfiesFT {n : ℕ} {C : CGroup G (Fin n)} (hs : C.IsString) :
    C.SatisfiesFT :=
  C.isFlagTransitive_toCosetGeometry_iff.mp hs.isFlagTransitive

/-- The coset geometry `C.toCosetGeometry` of any string C-group is a regular hypertope
(`thm:string-cgroup-polytope`(2)). -/
theorem IsString.isRegularHypertope {n : ℕ} {C : CGroup G (Fin n)} (hs : C.IsString) :
    C.toCosetGeometry.IsRegularHypertope :=
  C.isRegularHypertope_iff.mpr hs.satisfiesFT

section BenchmarkWitness

/-- Distinguished adjacent transpositions `(0 1)` and `(1 2)` generating `Equiv.Perm (Fin 3)`. -/
@[expose] def sym3Gen : Fin 2 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 1 2

/-- Evaluation of `sym3Gen` at `0`. -/
@[simp] theorem sym3Gen_zero : sym3Gen 0 = Equiv.swap 0 1 := rfl

/-- Evaluation of `sym3Gen` at `1`. -/
@[simp] theorem sym3Gen_one : sym3Gen 1 = Equiv.swap 1 2 := rfl

/-- Concrete rank-2 string C-group on `Equiv.Perm (Fin 3)` generated by the adjacent
transpositions `(0 1)` and `(1 2)` (symmetry group of the regular triangle). -/
@[expose] def symmetric3CGroup : CGroup (Equiv.Perm (Fin 3)) (Fin 2) where
  gen := sym3Gen
  gen_sq i := by fin_cases i <;> decide
  gen_ne_one i := by fin_cases i <;> decide
  closure_gen := by
    rw [eq_top_iff]
    intro σ _
    have h0 : sym3Gen 0 ∈ Subgroup.closure (Set.range sym3Gen) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have h1 : sym3Gen 1 ∈ Subgroup.closure (Set.range sym3Gen) :=
      Subgroup.subset_closure ⟨1, rfl⟩
    have hmem : ∀ τ : Equiv.Perm (Fin 3),
        τ = 1 ∨ τ = sym3Gen 0 ∨ τ = sym3Gen 1 ∨ τ = sym3Gen 0 * sym3Gen 1 * sym3Gen 0 ∨
          τ = sym3Gen 0 * sym3Gen 1 ∨ τ = sym3Gen 1 * sym3Gen 0 := by decide
    rcases hmem σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact h0
    · exact h1
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h0 h1) h0
    · exact Subgroup.mul_mem _ h0 h1
    · exact Subgroup.mul_mem _ h1 h0
  parabolic_inf J K := by
    classical
    have hfinJ := Set.toFinite J
    have hfinK := Set.toFinite K
    rw [← hfinJ.coe_toFinset, ← hfinK.coe_toFinset, ← Finset.coe_inter]
    set s := hfinJ.toFinset
    set t := hfinK.toFinset
    have hsub : ∀ A : Finset (Fin 2),
        (Subgroup.closure (sym3Gen '' (A : Set (Fin 2))) : Set (Equiv.Perm (Fin 3))) =
          {σ : Equiv.Perm (Fin 3) |
            (A = ∅ ∧ σ = 1) ∨
            (A = {0} ∧ (σ = 1 ∨ σ = sym3Gen 0)) ∨
            (A = {1} ∧ (σ = 1 ∨ σ = sym3Gen 1)) ∨
            (0 ∈ A ∧ 1 ∈ A)} := by
      intro A
      have h0A : 0 ∈ A → sym3Gen 0 ∈ Subgroup.closure (sym3Gen '' (A : Set (Fin 2))) :=
        fun h ↦ Subgroup.subset_closure ⟨0, h, rfl⟩
      have h1A : 1 ∈ A → sym3Gen 1 ∈ Subgroup.closure (sym3Gen '' (A : Set (Fin 2))) :=
        fun h ↦ Subgroup.subset_closure ⟨1, h, rfl⟩
      have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
      have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
      · have hcl : Subgroup.closure (sym3Gen '' (A : Set (Fin 2))) = ⊤ := by
          rw [eq_top_iff]
          intro τ _
          have h0g := h0A h0
          have h1g := h1A h1
          have hmem : ∀ τ : Equiv.Perm (Fin 3),
              τ = 1 ∨ τ = sym3Gen 0 ∨ τ = sym3Gen 1 ∨
                τ = sym3Gen 0 * sym3Gen 1 * sym3Gen 0 ∨
                τ = sym3Gen 0 * sym3Gen 1 ∨ τ = sym3Gen 1 * sym3Gen 0 := by decide
          rcases hmem τ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Subgroup.one_mem _
          · exact h0g
          · exact h1g
          · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h0g h1g) h0g
          · exact Subgroup.mul_mem _ h0g h1g
          · exact Subgroup.mul_mem _ h1g h0g
        rw [hcl, Subgroup.coe_top]
        ext σ
        simp [h0, h1]
      · have hA0 : A = {0} := by ext z; fin_cases z <;> simp [h0, h1]
        subst hA0
        have himg : sym3Gen '' (({0} : Finset (Fin 2)) : Set (Fin 2)) = {sym3Gen 0} := by
          simp
        rw [himg, ← Subgroup.zpowers_eq_closure]
        ext σ
        rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_ofPred_eq]
        have h1not : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
        simp only [Finset.singleton_ne_empty, h01, h1not, false_and, and_false, true_and,
          false_or, or_false]
        constructor
        · rintro ⟨k, rfl⟩
          have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
          have h2 : (sym3Gen 0) ^ (2 : ℤ) = 1 := by simp [sq]
          rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
          rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
        · rintro (rfl | rfl)
          · exact ⟨0, zpow_zero _⟩
          · exact ⟨1, zpow_one _⟩
      · have hA1 : A = {1} := by ext z; fin_cases z <;> simp [h0, h1]
        subst hA1
        have himg : sym3Gen '' (({1} : Finset (Fin 2)) : Set (Fin 2)) = {sym3Gen 1} := by
          simp
        rw [himg, ← Subgroup.zpowers_eq_closure]
        ext σ
        rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_ofPred_eq]
        have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
        simp only [Finset.singleton_ne_empty, h10, h0not, false_and, true_and, false_or, or_false]
        constructor
        · rintro ⟨k, rfl⟩
          have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
          have h2 : (sym3Gen 1) ^ (2 : ℤ) = 1 := by simp [sq]
          rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
          rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
        · rintro (rfl | rfl)
          · exact ⟨0, zpow_zero _⟩
          · exact ⟨1, zpow_one _⟩
      · have hAe : A = ∅ := by ext z; fin_cases z <;> simp [h0, h1]
        subst hAe
        ext σ
        simp
    ext σ
    rw [Subgroup.mem_inf, ← SetLike.mem_coe, ← SetLike.mem_coe, ← SetLike.mem_coe,
      hsub s, hsub t, hsub (s ∩ t)]
    simp only [Set.mem_ofPred_eq]
    suffices h : ∀ (A B : Finset (Fin 2)) (τ : Equiv.Perm (Fin 3)),
        ((A = ∅ ∧ τ = 1) ∨ (A = {0} ∧ (τ = 1 ∨ τ = sym3Gen 0)) ∨
          (A = {1} ∧ (τ = 1 ∨ τ = sym3Gen 1)) ∨ (0 ∈ A ∧ 1 ∈ A)) ∧
        ((B = ∅ ∧ τ = 1) ∨ (B = {0} ∧ (τ = 1 ∨ τ = sym3Gen 0)) ∨
          (B = {1} ∧ (τ = 1 ∨ τ = sym3Gen 1)) ∨ (0 ∈ B ∧ 1 ∈ B)) ↔
        ((A ∩ B = ∅ ∧ τ = 1) ∨ (A ∩ B = {0} ∧ (τ = 1 ∨ τ = sym3Gen 0)) ∨
          (A ∩ B = {1} ∧ (τ = 1 ∨ τ = sym3Gen 1)) ∨ (0 ∈ A ∩ B ∧ 1 ∈ A ∩ B)) from
      h s t σ
    intro A B τ
    have hneq : sym3Gen 0 ≠ sym3Gen 1 := by decide
    have hmem : ∀ X : Finset (Fin 2),
        ((X = ∅ ∧ τ = 1) ∨ (X = {0} ∧ (τ = 1 ∨ τ = sym3Gen 0)) ∨
          (X = {1} ∧ (τ = 1 ∨ τ = sym3Gen 1)) ∨ (0 ∈ X ∧ 1 ∈ X)) ↔
        (τ = 1 ∨ (0 ∈ X ∧ τ = sym3Gen 0) ∨ (1 ∈ X ∧ τ = sym3Gen 1) ∨ (0 ∈ X ∧ 1 ∈ X)) := by
      intro X
      by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
      · simp [h0, h1]
      · have hX : X = {0} := by ext z; fin_cases z <;> simp [h0, h1]
        subst hX
        have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
        simp [h01, h0, h1]
      · have hX : X = {1} := by ext z; fin_cases z <;> simp [h0, h1]
        subst hX
        have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
        simp [h10, h0, h1]
      · have hX : X = ∅ := by ext z; fin_cases z <;> simp [h0, h1]
        subst hX
        simp [h0, h1]
    rw [hmem A, hmem B, hmem (A ∩ B), Finset.mem_inter, Finset.mem_inter]
    constructor
    · rintro ⟨hA, hB⟩
      rcases hA with rfl | ⟨h0A, rfl⟩ | ⟨h1A, rfl⟩ | ⟨h0A, h1A⟩
      · exact Or.inl rfl
      · rcases hB with h1 | ⟨h0B, _⟩ | ⟨_, h01⟩ | ⟨h0B, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨⟨h0A, h0B⟩, rfl⟩)
        · exact (hneq h01).elim
        · exact Or.inr (Or.inl ⟨⟨h0A, h0B⟩, rfl⟩)
      · rcases hB with h1 | ⟨_, h10⟩ | ⟨h1B, _⟩ | ⟨_, h1B⟩
        · exact Or.inl h1
        · exact (hneq h10.symm).elim
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h1A, h1B⟩, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h1A, h1B⟩, rfl⟩))
      · rcases hB with rfl | ⟨h0B, rfl⟩ | ⟨h1B, rfl⟩ | ⟨h0B, h1B⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨⟨h0A, h0B⟩, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h1A, h1B⟩, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨h0A, h0B⟩, ⟨h1A, h1B⟩⟩))
    · rintro (rfl | ⟨⟨h0A, h0B⟩, rfl⟩ | ⟨⟨h1A, h1B⟩, rfl⟩ | ⟨⟨h0A, h0B⟩, ⟨h1A, h1B⟩⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl ⟨h0A, rfl⟩), Or.inr (Or.inl ⟨h0B, rfl⟩)⟩
      · exact ⟨Or.inr (Or.inr (Or.inl ⟨h1A, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨h1B, rfl⟩))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr ⟨h0A, h1A⟩)), Or.inr (Or.inr (Or.inr ⟨h0B, h1B⟩))⟩

/-- Distinguished generators of `symmetric3CGroup`. -/
@[simp] theorem symmetric3CGroup_gen (i : Fin 2) : symmetric3CGroup.gen i = sym3Gen i := rfl

/-- `symmetric3CGroup` is a string C-group. -/
theorem symmetric3CGroup_isString : symmetric3CGroup.IsString := by
  intro i j hij
  omega

/-- The coset geometry of `symmetric3CGroup` is a regular hypertope. -/
theorem symmetric3CGroup_isRegularHypertope :
    symmetric3CGroup.toCosetGeometry.IsRegularHypertope :=
  symmetric3CGroup_isString.isRegularHypertope

end BenchmarkWitness

end CGroup

end StringCGroup

end PaperLib.DiagramGeometry
