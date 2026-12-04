module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriFactorization
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ValuativeRel.Completion
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action

/-!
# Root Subgroups, Integral Torus, and Hecke Commensurability of the Iwahori Subgroup

Building on `PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriFactorization`,
this module establishes the root-theoretic and topological Hecke-pair structure of
`PadicGroups.iwahoriSubgroup F n` and `PadicGroups.integralGLSubgroup F n` inside `GL_n(F)`:

1. **Root transvections, integral diagonal torus, and Weyl permutations**: elementary transvections
   `PadicGroups.glTransvection`, their one-parameter group law `PadicGroups.glTransvection_mul`,
   the exact Iwahori root-subgroup criterion `PadicGroups.glTransvection_mem_iwahoriSubgroup_iff`,
   the integral diagonal torus `PadicGroups.integralTorusSubgroup` inside `iwahoriSubgroup`,
   embedded Iwahori triangular factorization `PadicGroups.iwahoriSubgroup_factorization` and
   `PadicGroups.iwahoriSubgroup_factorization_unique`, and the monomial Weyl-permutation criterion
   `PadicGroups.permutationGL_mem_iwahoriSubgroup_iff`.
2. **Compact-openness and Hecke commensurability over non-archimedean local fields**: openness and
   compactness of `𝒪[F]` and `𝓂[F]` (`PadicGroups.isOpen_integerSet`,
   `PadicGroups.isCompact_integerSet`, `PadicGroups.isOpen_maximalIdealSet`,
   `PadicGroups.isClosed_maximalIdealSet`), compact-openness of `integralGLSubgroup`,
   `iwahoriSubgroup`, and `proUnipotentIwahori` (`PadicGroups.isOpen_integralGLSubgroup`,
   `PadicGroups.isCompact_integralGLSubgroup`, `PadicGroups.isOpen_iwahoriSubgroup`,
   `PadicGroups.isCompact_iwahoriSubgroup`, `PadicGroups.isOpen_proUnipotentIwahori`,
   `PadicGroups.isCompact_proUnipotentIwahori`), bundled open subgroups
   `PadicGroups.integralGLOpenSubgroup` and `PadicGroups.iwahoriOpenSubgroup`, and Hecke
   commensurability (`PadicGroups.isHeckeTriple_integralGLSubgroup`,
   `PadicGroups.isHeckeTriple_iwahoriSubgroup`, `PadicGroups.isHeckeTriple_iwahori_integralGL`).

## Main declarations

* `PadicGroups.glTransvection`, `PadicGroups.glTransvection_zero`,
  `PadicGroups.glTransvection_mul`, `PadicGroups.glTransvection_inv`,
  `PadicGroups.glTransvection_mem_integralGLSubgroup_iff`,
  `PadicGroups.glTransvection_mem_iwahoriIntSubgroup_iff`,
  `PadicGroups.glTransvection_mem_iwahoriSubgroup_iff`
* `PadicGroups.integralTorusSubgroup`, `PadicGroups.diagGL_mem_integralTorusSubgroup_iff`,
  `PadicGroups.mem_integralTorusSubgroup_iff`,
  `PadicGroups.integralTorusSubgroup_le_iwahoriSubgroup`,
  `PadicGroups.integralTorusSubgroup_eq_diagonalTorus_inf_iwahoriSubgroup`,
  `PadicGroups.iwahoriSubgroup_factorization`, `PadicGroups.iwahoriSubgroup_factorization_unique`,
  `PadicGroups.permutationGL_mem_integralGLSubgroup`,
  `PadicGroups.permutationGL_mem_iwahoriSubgroup_iff`
* `PadicGroups.isOpen_integerSet`, `PadicGroups.isCompact_integerSet`,
  `PadicGroups.isOpen_maximalIdealSet`, `PadicGroups.isClosed_maximalIdealSet`,
  `PadicGroups.isOpen_integralGLSubgroup`, `PadicGroups.isCompact_integralGLSubgroup`,
  `PadicGroups.isOpen_iwahoriSubgroup`, `PadicGroups.isCompact_iwahoriSubgroup`,
  `PadicGroups.isOpen_proUnipotentIwahori`, `PadicGroups.isCompact_proUnipotentIwahori`,
  `PadicGroups.integralGLOpenSubgroup`, `PadicGroups.iwahoriOpenSubgroup`,
  `PadicGroups.isHeckeTriple_integralGLSubgroup`, `PadicGroups.isHeckeTriple_iwahoriSubgroup`,
  `PadicGroups.isHeckeTriple_iwahori_integralGL`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* P. Garrett (1997), *Buildings and Classical Groups*, Chapman & Hall, Chapter 10.
-/

@[expose] public section

namespace PadicGroups

open Matrix ValuativeRel IsLocalRing
open scoped Pointwise HeckeCosetModule

/-! ### 1. Root Transvections, Integral Torus, and Weyl Permutations -/

section TransvectionsAndTorus

/-- Elementary root transvection `1 + c E_{i,j} ∈ GL_n(F)` for distinct indices `i ≠ j`, with
explicit inverse `1 - c E_{i,j}`. -/
def glTransvection {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : F) :
    Matrix.GeneralLinearGroup (Fin n) F where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]

@[simp]
theorem glTransvection_val {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c : F) :
    (glTransvection i j hij c).1 = Matrix.transvection i j c :=
  rfl

@[simp]
theorem glTransvection_inv_val {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c : F) :
    (glTransvection i j hij c)⁻¹.1 = Matrix.transvection i j (-c) :=
  rfl

/-- At parameter `0`, the elementary transvection `glTransvection i j hij 0` is the identity. -/
@[simp]
theorem glTransvection_zero {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    glTransvection i j hij (0 : F) = 1 :=
  Units.ext (Matrix.transvection_zero i j)

/-- One-parameter root-subgroup law `x_{i,j}(c₁) x_{i,j}(c₂) = x_{i,j}(c₁ + c₂)`. -/
theorem glTransvection_mul {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c₁ c₂ : F) :
    glTransvection i j hij c₁ * glTransvection i j hij c₂ =
      glTransvection i j hij (c₁ + c₂) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j hij c₁ c₂)

/-- Inversion on a root subgroup negates the additive parameter. -/
@[simp]
theorem glTransvection_inv {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c : F) :
    (glTransvection i j hij c)⁻¹ = glTransvection i j hij (-c) :=
  Units.ext rfl

/-- Naturality of `glTransvection` along any ring homomorphism. -/
@[simp]
theorem map_glTransvection {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup.map φ (glTransvection i j hij c) =
      glTransvection i j hij (φ c) := by
  ext a b
  simp only [Matrix.GeneralLinearGroup.map_apply, glTransvection_val, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add, apply_ite φ, map_one,
    map_zero]

variable (F : Type*) [Field F] [ValuativeRel F]

private lemma transvection_entry_mem_integer {n : ℕ} (i j : Fin n) {c : F}
    (hc : c ∈ 𝒪[F]) (a b : Fin n) :
    Matrix.transvection i j c a b ∈ 𝒪[F] := by
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  refine Subring.add_mem 𝒪[F] ?_ ?_
  · split_ifs
    · exact 𝒪[F].one_mem
    · exact 𝒪[F].zero_mem
  · split_ifs
    · exact hc
    · exact 𝒪[F].zero_mem

/-- An elementary transvection `glTransvection i j hij c` lies in `integralGLSubgroup F n` if and
only if its parameter `c` lies in `𝒪[F]`. -/
theorem glTransvection_mem_integralGLSubgroup_iff {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c : F) :
    glTransvection i j hij c ∈ integralGLSubgroup F n ↔ c ∈ 𝒪[F] := by
  rw [mem_integralGLSubgroup_iff_entries]
  constructor
  · intro h
    have hij_entry : (glTransvection i j hij c).1 i j = c := by
      rw [glTransvection_val, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij,
        zero_add, Matrix.single_apply_same]
    rw [← hij_entry]
    exact h.1 i j
  · intro hc
    exact ⟨transvection_entry_mem_integer F i j hc,
      transvection_entry_mem_integer F i j (𝒪[F].neg_mem hc)⟩

/-- Integral-ring root-transvection criterion: `glTransvection i j hij c₀ ∈ iwahoriIntSubgroup F n`
iff either `i < j` (positive root) or `c₀ ∈ 𝓂[F]` (negative root). -/
theorem glTransvection_mem_iwahoriIntSubgroup_iff {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c₀ : 𝒪[F]) :
    glTransvection i j hij c₀ ∈ iwahoriIntSubgroup F n ↔
      i < j ∨ c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
  rw [mem_iwahoriIntSubgroup_iff_entries]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨fun _ ↦ Or.inl hlt, fun _ a b hba ↦ ?_⟩
    have hpair : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hlt hba
    rw [glTransvection_val, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply_ne (ne_of_gt hba), zero_add, Matrix.single_apply]
    simp only [hpair, ite_false]
    exact Ideal.zero_mem _
  · constructor
    · intro h
      refine Or.inr ?_
      have hij_entry : (glTransvection i j hij c₀).1 i j = c₀ := by
        rw [glTransvection_val, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij,
          zero_add, Matrix.single_apply_same]
      rw [← hij_entry]
      exact h i j hgt
    · rintro (hlt | hc₀)
      · exact absurd hlt (not_lt_of_gt hgt)
      · intro a b hba
        rw [glTransvection_val, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply_ne (ne_of_gt hba), zero_add]
        by_cases hpair : i = a ∧ j = b
        · rcases hpair with ⟨rfl, rfl⟩
          rw [Matrix.single_apply_same]
          exact hc₀
        · rw [Matrix.single_apply]
          simp only [hpair, ite_false]
          exact Ideal.zero_mem _

/-- Exact Iwahori root-subgroup membership criterion: `glTransvection i j hij c` lies in
`iwahoriSubgroup F n` iff either `i < j` and `c ∈ 𝒪[F]`, or `j < i` and `c` lifts to `𝓂[F]`. -/
theorem glTransvection_mem_iwahoriSubgroup_iff {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : F) :
    glTransvection i j hij c ∈ iwahoriSubgroup F n ↔
      (i < j ∧ c ∈ 𝒪[F]) ∨
      (j < i ∧ ∃ c₀ : 𝒪[F], (c₀ : F) = c ∧ c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]) := by
  constructor
  · intro hg
    have hc : c ∈ 𝒪[F] :=
      (glTransvection_mem_integralGLSubgroup_iff F i j hij c).mp
        (iwahoriSubgroup_le_integralGLSubgroup F n hg)
    let c₀ : 𝒪[F] := ⟨c, hc⟩
    have hmap : integralGLHom F n (glTransvection i j hij c₀) = glTransvection i j hij c := by
      rw [integralGLHom_apply, map_glTransvection]
      rfl
    rw [← hmap, integralGLHom_mem_iwahoriSubgroup_iff,
      glTransvection_mem_iwahoriIntSubgroup_iff] at hg
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl ⟨hlt, hc⟩
    · rcases hg with hlt | hc₀
      · exact absurd hlt (not_lt_of_gt hgt)
      · exact Or.inr ⟨hgt, c₀, rfl, hc₀⟩
  · rintro (⟨hlt, hc⟩ | ⟨_, c₀, rfl, hc₀⟩)
    · let c₀ : 𝒪[F] := ⟨c, hc⟩
      have hmap : integralGLHom F n (glTransvection i j hij c₀) = glTransvection i j hij c := by
        rw [integralGLHom_apply, map_glTransvection]
        rfl
      rw [← hmap, integralGLHom_mem_iwahoriSubgroup_iff,
        glTransvection_mem_iwahoriIntSubgroup_iff]
      exact Or.inl hlt
    · have hmap : integralGLHom F n (glTransvection i j hij c₀) =
          glTransvection i j hij (c₀ : F) := by
        rw [integralGLHom_apply, map_glTransvection]
        rfl
      rw [← hmap, integralGLHom_mem_iwahoriSubgroup_iff,
        glTransvection_mem_iwahoriIntSubgroup_iff]
      exact Or.inr hc₀

/-- The integral diagonal maximal torus `T_n(𝒪_F) ≤ GL_n(F)`, defined as the embedded image of
`TauCeti.diagonalTorus 𝒪[F] n` along `integralGLHom F n`. -/
noncomputable def integralTorusSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (TauCeti.diagonalTorus 𝒪[F] n).map (integralGLHom F n)

/-- A diagonal matrix `TauCeti.diagGL u` (`u : Fin n → Fˣ`) lies in `integralTorusSubgroup F n` iff
each coordinate `u i` and its inverse `(u i)⁻¹` lie in `𝒪[F]`. -/
theorem diagGL_mem_integralTorusSubgroup_iff {n : ℕ} (u : Fin n → Fˣ) :
    TauCeti.diagGL u ∈ integralTorusSubgroup F n ↔
      ∀ i : Fin n, (u i : F) ∈ 𝒪[F] ∧ (((u i)⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
  constructor
  · rintro ⟨g₀, hg₀, hmap⟩
    obtain ⟨t₀, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg₀
    intro i
    have hval : (u i : F) = (((t₀ i : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
      have hentry := congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) F ↦ x.1 i i) hmap
      rw [integralGLHom_val_apply, TauCeti.diagGL_apply, TauCeti.diagGL_apply] at hentry
      simpa using hentry.symm
    have hinv : (((u i)⁻¹ : Fˣ) : F) = ((((t₀ i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
      have hmul₀ : (t₀ i : 𝒪[F]) * (((t₀ i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := Units.mul_inv (t₀ i)
      have hmul : (((t₀ i : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((((t₀ i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1 := by
        simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using
          congrArg (fun x : 𝒪[F] ↦ (x : F)) hmul₀
      rw [← hval] at hmul
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right hmul
    exact ⟨hval ▸ ((t₀ i : 𝒪[F]ˣ) : 𝒪[F]).2, hinv ▸ ((((t₀ i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2)⟩
  · intro hu
    let t₀ : Fin n → 𝒪[F]ˣ := fun i ↦
      { val := ⟨(u i : F), (hu i).1⟩
        inv := ⟨(((u i)⁻¹ : Fˣ) : F), (hu i).2⟩
        val_inv := Subtype.ext (Units.mul_inv (u i))
        inv_val := Subtype.ext (Units.inv_mul (u i)) }
    refine ⟨TauCeti.diagGL t₀, TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t₀, rfl⟩, ?_⟩
    apply Units.ext
    ext i j
    rw [integralGLHom_val_apply]
    by_cases hij : i = j
    · subst hij
      simp [t₀]
    · simp [hij]

/-- Explicit characterization of elements of `integralTorusSubgroup F n` as diagonal matrices with
unit entries in `𝒪[F]`. -/
theorem mem_integralTorusSubgroup_iff {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ integralTorusSubgroup F n ↔
      ∃ u : Fin n → Fˣ,
        (∀ i : Fin n, (u i : F) ∈ 𝒪[F] ∧ (((u i)⁻¹ : Fˣ) : F) ∈ 𝒪[F]) ∧
        TauCeti.diagGL u = g := by
  constructor
  · rintro ⟨g₀, hg₀, rfl⟩
    obtain ⟨t₀, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg₀
    let u : Fin n → Fˣ := fun i ↦ Units.map (algebraMap 𝒪[F] F : 𝒪[F] →* F) (t₀ i)
    have hmap : integralGLHom F n (TauCeti.diagGL t₀) = TauCeti.diagGL u := by
      rw [integralGLHom_apply, TauCeti.map_diagGL]
    rw [hmap]
    refine ⟨u, ?_, rfl⟩
    exact (diagGL_mem_integralTorusSubgroup_iff F u).mp (by
      rw [← hmap]
      exact ⟨TauCeti.diagGL t₀, TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t₀, rfl⟩, rfl⟩)
  · rintro ⟨u, hu, rfl⟩
    exact (diagGL_mem_integralTorusSubgroup_iff F u).mpr hu

/-- The integral diagonal torus `integralTorusSubgroup F n` lies in `iwahoriSubgroup F n`. -/
theorem integralTorusSubgroup_le_iwahoriSubgroup (n : ℕ) :
    integralTorusSubgroup F n ≤ iwahoriSubgroup F n := by
  rintro g ⟨g₀, hg₀, rfl⟩
  rw [integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff_entries]
  obtain ⟨t₀, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg₀
  intro i j hji
  simp [ne_of_gt hji]

/-- `integralTorusSubgroup F n` is the intersection of `TauCeti.diagonalTorus F n` with
`iwahoriSubgroup F n`. -/
theorem integralTorusSubgroup_eq_diagonalTorus_inf_iwahoriSubgroup (n : ℕ) :
    integralTorusSubgroup F n = TauCeti.diagonalTorus F n ⊓ iwahoriSubgroup F n := by
  apply le_antisymm
  · intro g hg
    obtain ⟨u, _, rfl⟩ := (mem_integralTorusSubgroup_iff F g).mp hg
    exact ⟨TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨u, rfl⟩,
      integralTorusSubgroup_le_iwahoriSubgroup F n hg⟩
  · rintro g ⟨hdiag, hiw⟩
    obtain ⟨u, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hdiag
    obtain ⟨h₁, h₂⟩ := (mem_integralGLSubgroup_iff_entries F (TauCeti.diagGL u)).mp
      (iwahoriSubgroup_le_integralGLSubgroup F n hiw)
    rw [diagGL_mem_integralTorusSubgroup_iff]
    intro i
    refine ⟨by simpa using h₁ i i, ?_⟩
    have hinv_eq : (TauCeti.diagGL u)⁻¹ = TauCeti.diagGL u⁻¹ :=
      (map_inv TauCeti.diagGL u).symm
    have hinv : ((TauCeti.diagGL u)⁻¹).1 i i = (((u i)⁻¹ : Fˣ) : F) := by
      rw [hinv_eq, TauCeti.diagGL_apply]
      simp
    rw [← hinv]
    exact h₂ i i

/-- Embedded Iwahori triangular factorization inside `GL_n(F)`: every `g ∈ iwahoriSubgroup F n`
factors as `u_lower * t_diag * u_upper` with `u_lower ∈ iwahoriLowerSubgroup F n`,
`t_diag ∈ integralTorusSubgroup F n`, and
`u_upper ∈ (TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).map (integralGLHom F n)`. -/
theorem iwahoriSubgroup_factorization {n : ℕ} {g : Matrix.GeneralLinearGroup (Fin n) F}
    (hg : g ∈ iwahoriSubgroup F n) :
    ∃ u_lower ∈ iwahoriLowerSubgroup F n,
      ∃ t_diag ∈ integralTorusSubgroup F n,
        ∃ u_upper ∈ (TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).map (integralGLHom F n),
          g = u_lower * t_diag * u_upper := by
  obtain ⟨g₀, hg₀, rfl⟩ := (mem_iwahoriSubgroup_iff_exists F g).mp hg
  obtain ⟨uL, huL, tD, htD, uU, huU, rfl⟩ := iwahoriInt_factorization F hg₀
  refine ⟨integralGLHom F n uL, ⟨uL, huL, rfl⟩,
    integralGLHom F n tD, ⟨tD, htD, rfl⟩,
    integralGLHom F n uU, ⟨uU, huU, rfl⟩, ?_⟩
  rw [map_mul, map_mul]

/-- Uniqueness of the embedded Iwahori triangular factorization inside `GL_n(F)`. -/
theorem iwahoriSubgroup_factorization_unique {n : ℕ}
    {uL₁ uL₂ tD₁ tD₂ uU₁ uU₂ : Matrix.GeneralLinearGroup (Fin n) F}
    (huL₁ : uL₁ ∈ iwahoriLowerSubgroup F n)
    (huL₂ : uL₂ ∈ iwahoriLowerSubgroup F n)
    (htD₁ : tD₁ ∈ integralTorusSubgroup F n)
    (htD₂ : tD₂ ∈ integralTorusSubgroup F n)
    (huU₁ : uU₁ ∈ (TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).map (integralGLHom F n))
    (huU₂ : uU₂ ∈ (TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).map (integralGLHom F n))
    (heq : uL₁ * tD₁ * uU₁ = uL₂ * tD₂ * uU₂) :
    uL₁ = uL₂ ∧ tD₁ = tD₂ ∧ uU₁ = uU₂ := by
  obtain ⟨a₁, ha₁, rfl⟩ := huL₁
  obtain ⟨a₂, ha₂, rfl⟩ := huL₂
  obtain ⟨b₁, hb₁, rfl⟩ := htD₁
  obtain ⟨b₂, hb₂, rfl⟩ := htD₂
  obtain ⟨c₁, hc₁, rfl⟩ := huU₁
  obtain ⟨c₂, hc₂, rfl⟩ := huU₂
  have heq₀ : a₁ * b₁ * c₁ = a₂ * b₂ * c₂ := by
    apply integralGLHom_injective F n
    simpa [map_mul] using heq
  obtain ⟨rfl, rfl, rfl⟩ := iwahoriInt_factorization_unique F ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ heq₀
  exact ⟨rfl, rfl, rfl⟩

/-- Every coordinate-permutation matrix lies in `integralGLSubgroup F n`. -/
theorem permutationGL_mem_integralGLSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := F) σ ∈ integralGLSubgroup F n := by
  refine ⟨TauCeti.permutationGL (k := 𝒪[F]) σ, ?_⟩
  rw [integralGLHom_apply, TauCeti.map_permutationGL]

/-- A Weyl permutation matrix `TauCeti.permutationGL σ` lies in `iwahoriSubgroup F n` if and only
if `σ = 1`: upper-triangularity modulo `𝓂[F]` over the nontrivial residue field `𝓀[F]` forces
`σ j ≤ j` for every `j`, hence `σ = 1` by index-sum conservation. -/
@[simp]
theorem permutationGL_mem_iwahoriSubgroup_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := F) σ ∈ iwahoriSubgroup F n ↔ σ = 1 := by
  constructor
  · intro hmem
    have hmapF : integralGLHom F n (TauCeti.permutationGL (k := 𝒪[F]) σ) =
        TauCeti.permutationGL (k := F) σ := by
      rw [integralGLHom_apply, TauCeti.map_permutationGL]
    rw [← hmapF, integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff,
      residueGLHom_apply, TauCeti.map_permutationGL, TauCeti.UpperTriangularGroup.mem_iff] at hmem
    have hle : ∀ j : Fin n, (σ j).val ≤ j.val := by
      intro j
      by_contra hnot
      have hgt : j < σ j := Fin.lt_def.mpr (Nat.lt_of_not_ge hnot)
      have hzero : (TauCeti.permutationGL (k := 𝓀[F]) σ).1 (σ j) j = 0 := hmem hgt
      have hone : (TauCeti.permutationGL (k := 𝓀[F]) σ).1 (σ j) j = 1 := by
        simp [Equiv.Perm.permMatrix]
      exact one_ne_zero (hone.symm.trans hzero)
    have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), (σ j).val = j.val :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp (Equiv.sum_comp σ Fin.val)
    ext j
    exact heq j (Finset.mem_univ j)
  · rintro rfl
    rw [map_one]
    exact (iwahoriSubgroup F n).one_mem

end TransvectionsAndTorus

/-! ### 2. Compact-Openness and Hecke Commensurability over Local Fields -/

section LocalFieldTopology

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Submonoid of `n × n` matrices over `F` with entries in `𝒪[F]`. -/
private noncomputable def integralMatrixSubmonoid (n : ℕ) :
    Submonoid (Matrix (Fin n) (Fin n) F) where
  carrier := (𝒪[F] : Set F).matrix
  one_mem' := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact 𝒪[F].one_mem
    · rw [Matrix.one_apply_ne hij]
      exact 𝒪[F].zero_mem
  mul_mem' := by
    intro A B hA hB i j
    rw [Matrix.mul_apply]
    exact 𝒪[F].sum_mem fun k _ ↦ 𝒪[F].mul_mem (hA i k) (hB k j)

private lemma integralGLSubgroup_coe_eq_units (n : ℕ) :
    (integralGLSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) =
      ((integralMatrixSubmonoid F n).units : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  ext g
  exact mem_integralGLSubgroup_iff_entries F g

private lemma maximalIdealSet_eq_ball :
    {x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]} =
      {x : F | (valuation F).restrict x < 1} := by
  ext x
  rw [Set.mem_ofPred_eq, exists_maximalIdeal_lift_iff, Set.mem_ofPred_eq,
    Valuation.restrict_lt_one_iff]

private lemma iwahoriSubgroup_coe_eq_inter (n : ℕ) :
    (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) =
      (integralGLSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) ∩
        ⋂ p : {p : Fin n × Fin n // p.2 < p.1},
          (fun g : Matrix.GeneralLinearGroup (Fin n) F ↦ g.1 p.1.1 p.1.2) ⁻¹'
            {x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]} := by
  ext g
  simp only [SetLike.mem_coe, mem_iwahoriSubgroup_iff_entries_minimal,
    mem_integralGLSubgroup_iff_entries, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
    Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

private lemma proUnipotentIwahori_coe_eq_inter (n : ℕ) :
    (proUnipotentIwahori F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) =
      (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) ∩
        ⋂ i : Fin n,
          (fun g : Matrix.GeneralLinearGroup (Fin n) F ↦ g.1 i i - 1) ⁻¹'
            {x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]} := by
  ext g
  simp only [SetLike.mem_coe, mem_proUnipotentIwahori_iff_entries,
    mem_iwahoriSubgroup_iff_entries_minimal, mem_integralGLSubgroup_iff_entries,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h₁, h₂⟩, hsub, hdiag⟩ ↦ ⟨⟨h₁, h₂, hsub⟩, hdiag⟩,
    fun ⟨⟨h₁, h₂, hsub⟩, hdiag⟩ ↦ ⟨⟨h₁, h₂⟩, hsub, hdiag⟩⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- In a non-archimedean local field `F`, the valuation ring `𝒪[F]` is open in `F`. -/
theorem isOpen_integerSet : IsOpen (𝒪[F] : Set F) :=
  (valuation F).isOpen_integer

/-- In a non-archimedean local field `F`, the valuation ring `𝒪[F]` is compact in `F`. -/
theorem isCompact_integerSet : IsCompact (𝒪[F] : Set F) := by
  have hset : (𝒪[F] : Set F) = {x : F | valuation F x ≤ 1} := by
    ext x
    exact Valuation.mem_integer_iff (valuation F) x
  rw [hset]
  exact IsNonarchimedeanLocalField.isCompact_closedBall F 1

/-- In a non-archimedean local field `F`, the embedded maximal ideal
`{x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]}` is open in `F`. -/
theorem isOpen_maximalIdealSet :
    IsOpen {x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]} := by
  rw [maximalIdealSet_eq_ball F]
  exact (valuation F).isOpen_ball 1

/-- In a non-archimedean local field `F`, the embedded maximal ideal
`{x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]}` is closed in `F`. -/
theorem isClosed_maximalIdealSet :
    IsClosed {x : F | ∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]} := by
  rw [maximalIdealSet_eq_ball F]
  exact (valuation F).isClosed_ball 1

/-- `integralGLSubgroup F n` is an open subgroup of `GL_n(F)` over any non-archimedean local
field. -/
theorem isOpen_integralGLSubgroup (n : ℕ) :
    IsOpen (integralGLSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [integralGLSubgroup_coe_eq_units F n]
  exact Submonoid.isOpen_units (IsOpen.matrix (isOpen_integerSet F))

/-- `integralGLSubgroup F n` is a compact subgroup of `GL_n(F)` over any non-archimedean local
field. -/
theorem isCompact_integralGLSubgroup (n : ℕ) :
    IsCompact (integralGLSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [integralGLSubgroup_coe_eq_units F n]
  exact Submonoid.units_isCompact (IsCompact.matrix (isCompact_integerSet F))

/-- `iwahoriSubgroup F n` is an open subgroup of `GL_n(F)` over any non-archimedean local field. -/
theorem isOpen_iwahoriSubgroup (n : ℕ) :
    IsOpen (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [iwahoriSubgroup_coe_eq_inter F n]
  refine (isOpen_integralGLSubgroup F n).inter (isOpen_iInter_of_finite fun p ↦ ?_)
  exact (isOpen_maximalIdealSet F).preimage (Units.continuous_val.matrix_elem p.1.1 p.1.2)

/-- `iwahoriSubgroup F n` is a compact subgroup of `GL_n(F)` over any non-archimedean local
field. -/
theorem isCompact_iwahoriSubgroup (n : ℕ) :
    IsCompact (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [iwahoriSubgroup_coe_eq_inter F n]
  refine (isCompact_integralGLSubgroup F n).inter_right (isClosed_iInter fun p ↦ ?_)
  exact (isClosed_maximalIdealSet F).preimage (Units.continuous_val.matrix_elem p.1.1 p.1.2)

/-- The pro-unipotent radical `proUnipotentIwahori F n` is open in `GL_n(F)`. -/
theorem isOpen_proUnipotentIwahori (n : ℕ) :
    IsOpen (proUnipotentIwahori F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [proUnipotentIwahori_coe_eq_inter F n]
  refine (isOpen_iwahoriSubgroup F n).inter (isOpen_iInter_of_finite fun i ↦ ?_)
  exact (isOpen_maximalIdealSet F).preimage
    ((Units.continuous_val.matrix_elem i i).sub continuous_const)

/-- The pro-unipotent radical `proUnipotentIwahori F n` is compact in `GL_n(F)`. -/
theorem isCompact_proUnipotentIwahori (n : ℕ) :
    IsCompact (proUnipotentIwahori F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  rw [proUnipotentIwahori_coe_eq_inter F n]
  refine (isCompact_iwahoriSubgroup F n).inter_right (isClosed_iInter fun i ↦ ?_)
  exact (isClosed_maximalIdealSet F).preimage
    ((Units.continuous_val.matrix_elem i i).sub continuous_const)

/-- Bundled maximal compact open subgroup `GL_n(𝒪_F) ≤ GL_n(F)`. -/
noncomputable abbrev integralGLOpenSubgroup (n : ℕ) :
    OpenSubgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  ⟨integralGLSubgroup F n, isOpen_integralGLSubgroup F n⟩

theorem coe_integralGLOpenSubgroup (n : ℕ) :
    (integralGLOpenSubgroup F n).toSubgroup = integralGLSubgroup F n :=
  rfl

/-- Bundled compact open Iwahori subgroup `I_n(F) ≤ GL_n(F)`. -/
noncomputable abbrev iwahoriOpenSubgroup (n : ℕ) :
    OpenSubgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  ⟨iwahoriSubgroup F n, isOpen_iwahoriSubgroup F n⟩

theorem coe_iwahoriOpenSubgroup (n : ℕ) :
    (iwahoriOpenSubgroup F n).toSubgroup = iwahoriSubgroup F n :=
  rfl

private theorem isFiniteRelIndex_conj_of_isCompact_openSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    (MulAut.conj g • K.toSubgroup).IsFiniteRelIndex K.toSubgroup := by
  have hcomp : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have hopen_conj : IsOpen ((MulAut.conj g • K.toSubgroup : Subgroup G) : Set G) := by
    have hset : ((MulAut.conj g • K.toSubgroup : Subgroup G) : Set G) =
        (fun x : G ↦ g⁻¹ * x * g) ⁻¹' (K : Set G) := by
      ext x
      change x ∈ MulAut.conj g • K.toSubgroup ↔ g⁻¹ * x * g ∈ K
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      rfl
    rw [hset]
    exact K.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hopen_sub :=
    Subgroup.subgroupOf_isOpen K.toSubgroup (MulAut.conj g • K.toSubgroup) hopen_conj
  have hfin : Finite (K.toSubgroup ⧸ (MulAut.conj g • K.toSubgroup).subgroupOf K.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ hopen_sub
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

private theorem isHeckeTriple_top_of_isCompact_openSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup := by
  refine IsHeckeTriple.of_diagonal le_top fun g _ ↦ ?_
  change g ∈ Subgroup.Commensurable.commensurator K.toSubgroup
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  refine ⟨isFiniteRelIndex_conj_of_isCompact_openSubgroup K hK g, ?_⟩
  have hinv :=
    (isFiniteRelIndex_conj_of_isCompact_openSubgroup K hK g⁻¹).map (MulAut.conj g : G →* G)
  have hmap₁ : (MulAut.conj g⁻¹ • K.toSubgroup).map (MulAut.conj g : G →* G) = K.toSubgroup := by
    change MulAut.conj g • (MulAut.conj g⁻¹ • K.toSubgroup) = K.toSubgroup
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hmap₂ : K.toSubgroup.map (MulAut.conj g : G →* G) = MulAut.conj g • K.toSubgroup := rfl
  rwa [hmap₁, hmap₂] at hinv

/-- Every element of `GL_n(F)` commensurates `integralGLSubgroup F n`, forming the spherical Hecke
pair `(GL_n(𝒪_F), GL_n(F))`. -/
theorem isHeckeTriple_integralGLSubgroup (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (integralGLSubgroup F n) (integralGLSubgroup F n) :=
  isHeckeTriple_top_of_isCompact_openSubgroup (integralGLOpenSubgroup F n)
    (isCompact_integralGLSubgroup F n)

scoped instance instIsHeckeTripleIntegralGLSubgroup (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (integralGLSubgroup F n) (integralGLSubgroup F n) :=
  isHeckeTriple_integralGLSubgroup F n

/-- Every element of `GL_n(F)` commensurates `iwahoriSubgroup F n`, forming the Iwahori–Matsumoto
Hecke pair `(I_n(F), GL_n(F))`. -/
theorem isHeckeTriple_iwahoriSubgroup (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (iwahoriSubgroup F n) (iwahoriSubgroup F n) :=
  isHeckeTriple_top_of_isCompact_openSubgroup (iwahoriOpenSubgroup F n)
    (isCompact_iwahoriSubgroup F n)

scoped instance instIsHeckeTripleIwahoriSubgroup (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (iwahoriSubgroup F n) (iwahoriSubgroup F n) :=
  isHeckeTriple_iwahoriSubgroup F n

/-- `iwahoriSubgroup F n` and `integralGLSubgroup F n` are commensurable compact open subgroups of
`GL_n(F)`, forming a mixed Hecke triple `(I_n(F), GL_n(F), GL_n(𝒪_F))`. -/
theorem isHeckeTriple_iwahori_integralGL (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (iwahoriSubgroup F n) (integralGLSubgroup F n) := by
  have hcompK : CompactSpace (integralGLSubgroup F n) :=
    isCompact_iff_compactSpace.mp (isCompact_integralGLSubgroup F n)
  have hopen_sub := Subgroup.subgroupOf_isOpen (integralGLSubgroup F n) (iwahoriSubgroup F n)
    (isOpen_iwahoriSubgroup F n)
  have hfin : Finite (integralGLSubgroup F n ⧸
      (iwahoriSubgroup F n).subgroupOf (integralGLSubgroup F n)) :=
    Subgroup.quotient_finite_of_isOpen _ hopen_sub
  have hrel₁ : (iwahoriSubgroup F n).IsFiniteRelIndex (integralGLSubgroup F n) :=
    ⟨Subgroup.index_ne_zero_of_finite⟩
  have hrel₂ : (integralGLSubgroup F n).IsFiniteRelIndex (iwahoriSubgroup F n) :=
    ⟨by
      rw [Subgroup.relIndex_eq_one.mpr (iwahoriSubgroup_le_integralGLSubgroup F n)]
      exact one_ne_zero⟩
  exact
    { left_le := le_top
      right_le := le_top
      commensurable := ⟨hrel₁, hrel₂⟩
      le_commensurator_right := (isHeckeTriple_integralGLSubgroup F n).le_commensurator_right }

end LocalFieldTopology

end PadicGroups
