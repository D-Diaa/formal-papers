module

public import PaperLib.RingTheory.GradedAlgebra.Veronese
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Veronese Graded Subrings, Prime Correspondence, and Homogeneous Localizations

Formalizes the `d`-th Veronese subring `A^{(d)}` and reindexed `ℕ`-grading of an `ℕ`-graded
commutative ring or `R`-algebra, the Veronese homogeneous prime correspondence and Zariski
homeomorphism `ProjectiveSpectrum (veroneseGrade 𝒜 d) ≃ₜ ProjectiveSpectrum 𝒜`, and the canonical
ring isomorphisms of degree-zero homogeneous localizations `(A^{(d)})_{(g)} ≃+* A_{(g)}` and stalks
`(A^{(d)})_{(𝔮)} ≃+* A_{(𝔭_𝔮)}`.

## Main declarations

- `GradedRing.veroneseSubring`, `GradedRing.veroneseGrade`, `GradedRing.veroneseGradedRing`,
  `GradedRing.veroneseZeroRingEquiv`
- `GradedAlgebra.veroneseSubalgebra`, `GradedAlgebra.veroneseSubmodule`,
  `GradedAlgebra.veroneseGradedAlgebra`, `GradedAlgebra.veroneseZeroAlgEquiv`,
  `GradedAlgebra.veroneseOneLinearEquiv`
- `ProjectiveSpectrum.veroneseContract`, `ProjectiveSpectrum.veroneseLift`,
  `ProjectiveSpectrum.veroneseHomeomorph`
- `HomogeneousLocalization.veroneseAwayRingEquiv`,
  `HomogeneousLocalization.veroneseAtPrimeRingEquiv`
-/

public section

open DirectSum HomogeneousLocalization

/-! ### Part 1: Veronese Graded Subrings and Reindexed Gradings -/

namespace GradedRing
section Subring
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The `d`-th Veronese subring `A^{(d)} = {x ∈ A | ∀ i, ¬ d ∣ i → proj_i(x) = 0}`. -/
def veroneseSubring (d : ℕ) : Subring A where
  carrier := {x : A | ∀ i : ℕ, ¬ d ∣ i → (decompose 𝒜 x i : A) = 0}
  zero_mem' _ _ := by simp
  one_mem' i hi := (eq_or_ne i 0).elim (fun h ↦ absurd (h ▸ dvd_zero d) hi) fun hi0 ↦
    decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem hi0.symm
  add_mem' {x y} hx hy i hi := by
    rw [← GradedRing.proj_apply, map_add, GradedRing.proj_apply, GradedRing.proj_apply,
      hx i hi, hy i hi, add_zero]
  neg_mem' {x} hx i hi := by
    rw [← GradedRing.proj_apply, map_neg, GradedRing.proj_apply, hx i hi, neg_zero]
  mul_mem' {x y} hx hy i hi := by
    classical
    rw [← sum_support_decompose 𝒜 x, ← sum_support_decompose 𝒜 y, Finset.sum_mul,
      ← GradedRing.proj_apply, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [GradedRing.proj_apply]; by_cases hjk : j + k = i
    · by_cases hdj : d ∣ j
      · simp [hy k fun hdk ↦ hi (hjk ▸ dvd_add hdj hdk)]
      · simp [hx j hdj]
    · exact decompose_of_mem_ne 𝒜
        (SetLike.mul_mem_graded (decompose 𝒜 x j).2 (decompose 𝒜 y k).2) hjk

/-- Definitional carrier expansion of `GradedRing.veroneseSubring`. -/
theorem veroneseSubring_def (d : ℕ) : (veroneseSubring 𝒜 d : Set A) =
    {x : A | ∀ i : ℕ, ¬ d ∣ i → (decompose 𝒜 x i : A) = 0} := (rfl)

@[simp, grind =] theorem mem_veroneseSubring_iff {d : ℕ} {x : A} :
    x ∈ veroneseSubring 𝒜 d ↔ ∀ i : ℕ, ¬ d ∣ i → (decompose 𝒜 x i : A) = 0 := Iff.rfl

/-- Any homogeneous element of degree `n * d` belongs to `veroneseSubring 𝒜 d`. -/
theorem mem_veroneseSubring_of_mem_mul {d n : ℕ} {a : A} (ha : a ∈ 𝒜 (n * d)) :
    a ∈ veroneseSubring 𝒜 d := fun _ hi ↦
  decompose_of_mem_ne 𝒜 ha fun h ↦ hi (h ▸ dvd_mul_left d n)

/-- Any homogeneous element whose degree is divisible by `d` belongs to `veroneseSubring 𝒜 d`. -/
theorem mem_veroneseSubring_of_mem_of_dvd {d i : ℕ} {a : A} (ha : a ∈ 𝒜 i) (hdi : d ∣ i) :
    a ∈ veroneseSubring 𝒜 d := by
  obtain ⟨n, rfl⟩ := hdi; exact mem_veroneseSubring_of_mem_mul 𝒜 (mul_comm d n ▸ ha)

/-- The `d`-th power of any homogeneous element `a ∈ 𝒜 i` belongs to `veroneseSubring 𝒜 d`. -/
theorem pow_mem_veroneseSubring {d i : ℕ} {a : A} (ha : a ∈ 𝒜 i) : a ^ d ∈ veroneseSubring 𝒜 d :=
  mem_veroneseSubring_of_mem_mul 𝒜
    (by simpa only [smul_eq_mul, mul_comm d] using SetLike.pow_mem_graded d ha)

/-- The `1`-st Veronese subring is the entire ring `⊤`. -/
@[simp] theorem veroneseSubring_one : veroneseSubring 𝒜 1 = ⊤ := by ext; simp

/-- Membership in the `0`-th Veronese subring is equivalent to lying in `𝒜 0`. -/
theorem veroneseSubring_zero_eq {x : A} : x ∈ veroneseSubring 𝒜 0 ↔ x ∈ 𝒜 0 := by
  rw [mem_veroneseSubring_iff]
  refine ⟨fun hx ↦ ?_, fun hx i hi ↦ decompose_of_mem_ne 𝒜 hx fun h ↦ hi (h ▸ dvd_zero 0)⟩
  classical
  rw [← sum_support_decompose 𝒜 x]; refine sum_mem fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (decompose 𝒜 x 0).2
  · rw [hx i (by simpa [zero_dvd_iff] using hi0)]; exact zero_mem _

/-- The `d`-th Veronese subring is homogeneous in the ambient grading `𝒜`. -/
theorem isHomogeneous_veroneseSubring (d : ℕ) :
    SetLike.IsHomogeneous 𝒜 (veroneseSubring 𝒜 d) := fun i x hx j hj ↦ by
  by_cases hij : i = j
  · subst hij; rw [decompose_of_mem_same 𝒜 (decompose 𝒜 x i).2]; exact hx i hj
  · exact decompose_of_mem_ne 𝒜 (decompose 𝒜 x i).2 hij

/-- The `n`-th reindexed Veronese graded piece `(A^{(d)})_n = {x ∈ A^{(d)} | x ∈ A_{n d}}`. -/
def veroneseGrade (d n : ℕ) : AddSubgroup (veroneseSubring 𝒜 d) :=
  (AddSubgroup.ofClass (𝒜 (n * d))).comap (veroneseSubring 𝒜 d).subtype

/-- Definitional expansion of `GradedRing.veroneseGrade`. -/
theorem veroneseGrade_def (d n : ℕ) : veroneseGrade 𝒜 d n =
    (AddSubgroup.ofClass (𝒜 (n * d))).comap (veroneseSubring 𝒜 d).subtype := (rfl)

@[simp, grind =] theorem mem_veroneseGrade_iff {d n : ℕ} {x : veroneseSubring 𝒜 d} :
    x ∈ veroneseGrade 𝒜 d n ↔ (x : A) ∈ 𝒜 (n * d) := Iff.rfl

/-- Multiplicative graded monoid structure on `veroneseGrade 𝒜 d`. -/
instance veroneseGradedMonoid (d : ℕ) : SetLike.GradedMonoid (veroneseGrade 𝒜 d) :=
  { one_mem := by rw [mem_veroneseGrade_iff, zero_mul]; exact SetLike.GradedOne.one_mem
    mul_mem := fun _ _ _ _ hx hy ↦ by
      rw [mem_veroneseGrade_iff, Subring.coe_mul, add_mul]; exact SetLike.mul_mem_graded hx hy }

private def veronesePieceAddHom {d : ℕ} (i : ℕ) (h : d ∣ i) : 𝒜 i →+ veroneseGrade 𝒜 d (i / d) :=
  ⟨⟨fun a ↦ ⟨⟨(a : A), mem_veroneseSubring_of_mem_of_dvd 𝒜 a.2 h⟩, by
    rw [mem_veroneseGrade_iff, Nat.div_mul_cancel h]; exact a.2⟩, (rfl)⟩, fun _ _ ↦ (rfl)⟩

/-- Additive decomposition map sending `veroneseSubring 𝒜 d` to `⨁ n, veroneseGrade 𝒜 d n`. -/
noncomputable def veroneseDecomposeAddHom (d : ℕ) :
    veroneseSubring 𝒜 d →+ ⨁ n, veroneseGrade 𝒜 d n :=
  (DirectSum.toAddMonoid fun i : ℕ ↦
    if h : d ∣ i then
      (DirectSum.of (fun n ↦ veroneseGrade 𝒜 d n) (i / d)).comp (veronesePieceAddHom 𝒜 i h)
    else 0).comp
    ((decomposeAddEquiv 𝒜).toAddMonoidHom.comp (veroneseSubring 𝒜 d).subtype.toAddMonoidHom)

private lemma veroneseDecomposeAddHom_left_inv {d : ℕ} (x : veroneseSubring 𝒜 d) :
    DirectSum.coeAddMonoidHom (veroneseGrade 𝒜 d) (veroneseDecomposeAddHom 𝒜 d x) = x := by
  rcases x with ⟨x, hx⟩; apply Subtype.ext; classical
  change ((DirectSum.coeAddMonoidHom (veroneseGrade 𝒜 d)
    (veroneseDecomposeAddHom 𝒜 d ⟨x, hx⟩) : veroneseSubring 𝒜 d) : A) = x
  refine Eq.trans ?_ (sum_support_decompose 𝒜 x)
  rw [veroneseDecomposeAddHom, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  change ((DirectSum.coeAddMonoidHom (veroneseGrade 𝒜 d)
    (DirectSum.toAddMonoid _ (decompose 𝒜 x)) : veroneseSubring 𝒜 d) : A) =
      ∑ i ∈ (decompose 𝒜 x).support, (decompose 𝒜 x i : A)
  conv_lhs =>
    rw [← sum_support_of (decompose 𝒜 x), map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DirectSum.toAddMonoid_of]; split_ifs with hdi
  · rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]; rfl
  · simp [hx i hdi]

private lemma veroneseDecomposeAddHom_right_inv {d : ℕ} (hd : 0 < d)
    (y : ⨁ n, veroneseGrade 𝒜 d n) :
    veroneseDecomposeAddHom 𝒜 d (DirectSum.coeAddMonoidHom (veroneseGrade 𝒜 d) y) = y := by
  refine DFunLike.congr_fun (f := (veroneseDecomposeAddHom 𝒜 d).comp
    (DirectSum.coeAddMonoidHom (veroneseGrade 𝒜 d))) (g := AddMonoidHom.id _) ?_ y
  ext n ⟨⟨a, _⟩, ha⟩ : 2
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
    veroneseDecomposeAddHom]
  have ha' : a ∈ 𝒜 (n * d) := ha; change DirectSum.toAddMonoid _ (decompose 𝒜 a) = _
  rw [decompose_of_mem 𝒜 ha', DirectSum.toAddMonoid_of]; split_ifs with hdi
  · rw [AddMonoidHom.comp_apply]
    exact DirectSum.of_eq_of_gradedMonoid_eq
      (Sigma.subtype_ext (Nat.mul_div_cancel n hd) (Subtype.ext rfl))
  · exact absurd (dvd_mul_left d n) hdi

/-- Direct-sum decomposition of `veroneseSubring 𝒜 d` into `veroneseGrade 𝒜 d` for `0 < d`. -/
@[instance_reducible] noncomputable def veroneseDecomposition {d : ℕ} (hd : 0 < d) :
    DirectSum.Decomposition (veroneseGrade 𝒜 d) :=
  ⟨veroneseDecomposeAddHom 𝒜 d, veroneseDecomposeAddHom_left_inv 𝒜,
    veroneseDecomposeAddHom_right_inv 𝒜 hd⟩

/-- Direct-sum decomposition instance on `veroneseGrade 𝒜 d` for `[NeZero d]`. -/
noncomputable instance instVeroneseDecomposition (d : ℕ) [NeZero d] :
    DirectSum.Decomposition (veroneseGrade 𝒜 d) := veroneseDecomposition 𝒜 (NeZero.pos d)

/-- `ℕ`-graded commutative ring structure on `veroneseSubring 𝒜 d` for `0 < d`. -/
@[instance_reducible] noncomputable def veroneseGradedRing {d : ℕ} (hd : 0 < d) :
    GradedRing (veroneseGrade 𝒜 d) :=
  let _ := veroneseDecomposition 𝒜 hd
  { (inferInstance : SetLike.GradedMonoid (veroneseGrade 𝒜 d)), veroneseDecomposition 𝒜 hd with }

/-- `ℕ`-graded commutative ring instance on `veroneseGrade 𝒜 d` for `[NeZero d]`. -/
noncomputable instance instVeroneseGradedRing (d : ℕ) [NeZero d] : GradedRing (veroneseGrade 𝒜 d) :=
  veroneseGradedRing 𝒜 (NeZero.pos d)

/-- In the reindexed Veronese grading (`[NeZero d]`), component `n` equals component `n * d`. -/
@[simp] theorem coe_decompose_veroneseGrade {d : ℕ} [NeZero d] (x : veroneseSubring 𝒜 d) (n : ℕ) :
    (((decompose (veroneseGrade 𝒜 d) x n : veroneseGrade 𝒜 d n) : veroneseSubring 𝒜 d) : A) =
      (decompose 𝒜 (x : A) (n * d) : A) :=
  DirectSum.map_decompose_shift (veroneseGrade 𝒜 d) 𝒜
    (veroneseSubring 𝒜 d).subtype.toAddMonoidHom (· * d) (mul_left_injective₀ (NeZero.ne d))
    (fun _ _ hy ↦ hy) n x

/-- Canonical ring isomorphism `(A^{(d)})_0 ≃+* A_0` in degree zero. -/
def veroneseZeroRingEquiv (d : ℕ) : veroneseGrade 𝒜 d 0 ≃+* 𝒜 0 :=
  ⟨⟨fun x ↦ ⟨(x.1 : A), by simpa only [mem_veroneseGrade_iff, zero_mul] using x.2⟩,
    fun y ↦ ⟨⟨(y : A), mem_veroneseSubring_of_mem_mul 𝒜 (n := 0) (by simp)⟩,
      by simpa only [mem_veroneseGrade_iff, zero_mul] using y.2⟩, fun _ ↦ (rfl), fun _ ↦ (rfl)⟩,
    fun _ _ ↦ (rfl), fun _ _ ↦ (rfl)⟩

@[simp, grind =] theorem coe_veroneseZeroRingEquiv_apply (d : ℕ) (x : veroneseGrade 𝒜 d 0) :
    (veroneseZeroRingEquiv 𝒜 d x : A) = (x.1 : A) := (rfl)

@[simp, grind =] theorem coe_veroneseZeroRingEquiv_symm_apply (d : ℕ) (y : 𝒜 0) :
    (((veroneseZeroRingEquiv 𝒜 d).symm y : veroneseGrade 𝒜 d 0).1 : A) = (y : A) := (rfl)
end Subring
end GradedRing
namespace GradedAlgebra
section Subalgebra
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
/-- Definitional carrier equality between `veroneseSubalgebra` and `veroneseSubring`. -/
theorem veroneseSubalgebra_toSubring (d : ℕ) :
    (veroneseSubalgebra 𝒜 d).toSubring = GradedRing.veroneseSubring 𝒜 d := (rfl)

/-- The `n`-th reindexed Veronese `R`-submodule `(A^{(d)})_n = {x ∈ A^{(d)} | x ∈ A_{n d}}`. -/
def veroneseSubmodule (d n : ℕ) : Submodule R (veroneseSubalgebra 𝒜 d) :=
  (𝒜 (n * d)).comap (veroneseSubalgebra 𝒜 d).val.toLinearMap

/-- Definitional expansion of `GradedAlgebra.veroneseSubmodule`. -/
theorem veroneseSubmodule_def (d n : ℕ) :
    veroneseSubmodule 𝒜 d n = (𝒜 (n * d)).comap (veroneseSubalgebra 𝒜 d).val.toLinearMap := (rfl)

@[simp, grind =] theorem mem_veroneseSubmodule_iff {d n : ℕ} {x : veroneseSubalgebra 𝒜 d} :
    x ∈ veroneseSubmodule 𝒜 d n ↔ (x : A) ∈ 𝒜 (n * d) := Iff.rfl

/-- Multiplicative graded monoid structure on `veroneseSubmodule 𝒜 d`. -/
instance veroneseSubmoduleGradedMonoid (d : ℕ) : SetLike.GradedMonoid (veroneseSubmodule 𝒜 d) :=
  { one_mem := by
      rw [mem_veroneseSubmodule_iff, OneMemClass.coe_one, zero_mul]; exact SetLike.GradedOne.one_mem
    mul_mem := fun _ _ _ _ hx hy ↦ by
      rw [mem_veroneseSubmodule_iff, MulMemClass.coe_mul, add_mul]
      exact SetLike.mul_mem_graded hx hy }

/-- Direct-sum decomposition of `veroneseSubalgebra 𝒜 d` into `veroneseSubmodule 𝒜 d` (`0 < d`). -/
@[instance_reducible] noncomputable def veroneseSubmoduleDecomposition {d : ℕ} (hd : 0 < d) :
    DirectSum.Decomposition (veroneseSubmodule 𝒜 d) :=
  ⟨GradedRing.veroneseDecomposeAddHom 𝒜 d, (GradedRing.veroneseDecomposition 𝒜 hd).left_inv,
    (GradedRing.veroneseDecomposition 𝒜 hd).right_inv⟩

/-- Direct-sum decomposition instance on `veroneseSubmodule 𝒜 d` for `[NeZero d]`. -/
noncomputable instance instVeroneseSubmoduleDecomposition (d : ℕ) [NeZero d] :
    DirectSum.Decomposition (veroneseSubmodule 𝒜 d) :=
  veroneseSubmoduleDecomposition 𝒜 (NeZero.pos d)

/-- `ℕ`-graded `R`-algebra structure on `veroneseSubalgebra 𝒜 d` for `0 < d`. -/
@[instance_reducible] noncomputable def veroneseGradedAlgebra {d : ℕ} (hd : 0 < d) :
    GradedAlgebra (veroneseSubmodule 𝒜 d) :=
  let _ := veroneseSubmoduleDecomposition 𝒜 hd
  { (inferInstance : SetLike.GradedMonoid (veroneseSubmodule 𝒜 d)),
    veroneseSubmoduleDecomposition 𝒜 hd with }

/-- `ℕ`-graded `R`-algebra instance on `veroneseSubmodule 𝒜 d` for `[NeZero d]`. -/
noncomputable instance instVeroneseGradedAlgebra (d : ℕ) [NeZero d] :
    GradedAlgebra (veroneseSubmodule 𝒜 d) := veroneseGradedAlgebra 𝒜 (NeZero.pos d)

/-- Canonical `R`-algebra isomorphism `(A^{(d)})_0 ≃ₐ[R] A_0` in degree zero. -/
def veroneseZeroAlgEquiv (d : ℕ) : veroneseSubmodule 𝒜 d 0 ≃ₐ[R] 𝒜 0 :=
  { GradedRing.veroneseZeroRingEquiv 𝒜 d with commutes' := fun _ ↦ (rfl) }

@[simp, grind =] theorem coe_veroneseZeroAlgEquiv_apply (d : ℕ) (x : veroneseSubmodule 𝒜 d 0) :
    (veroneseZeroAlgEquiv 𝒜 d x : A) = (x.1 : A) := (rfl)

@[simp, grind =] theorem coe_veroneseZeroAlgEquiv_symm_apply (d : ℕ) (y : 𝒜 0) :
    (((veroneseZeroAlgEquiv 𝒜 d).symm y : veroneseSubmodule 𝒜 d 0).1 : A) = (y : A) := (rfl)

/-- Canonical `R`-linear isomorphism `(A^{(d)})_1 ≃ₗ[R] A_d` in reindexed degree one. -/
def veroneseOneLinearEquiv (d : ℕ) : veroneseSubmodule 𝒜 d 1 ≃ₗ[R] 𝒜 d :=
  { toFun := fun y ↦ ⟨(y.1 : A), by have hy : (y.1 : A) ∈ 𝒜 (1 * d) := y.2; rwa [one_mul] at hy⟩
    invFun := fun z ↦
      ⟨⟨(z : A), mem_veroneseSubalgebra_of_mem_mul 𝒜 (n := 1) (by rw [one_mul]; exact z.2)⟩,
        by change (z : A) ∈ 𝒜 (1 * d); rw [one_mul]; exact z.2⟩
    left_inv := fun _ ↦ (rfl), right_inv := fun _ ↦ (rfl)
    map_add' := fun _ _ ↦ (rfl), map_smul' := fun _ _ ↦ (rfl) }
end Subalgebra
end GradedAlgebra
/-! ### Part 2: Veronese Prime Correspondence, Zariski Homeomorphism, and Localizations -/
namespace ProjectiveSpectrum
section VeroneseHomeomorph
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ) [NeZero d]
/-- Contraction of a relevant homogeneous prime `𝔭 ∈ Proj(A)` to `veroneseGrade 𝒜 d`. -/
noncomputable def veroneseContract (p : ProjectiveSpectrum 𝒜) :
    ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d) where
  asHomogeneousIdeal :=
    { __ := p.asHomogeneousIdeal.toIdeal.comap (GradedRing.veroneseSubring 𝒜 d).subtype
      is_homogeneous' := fun n x hx ↦ by
        change (((decompose (GradedRing.veroneseGrade 𝒜 d) x n : _) : _) : A) ∈ p.asHomogeneousIdeal
        rw [GradedRing.coe_decompose_veroneseGrade 𝒜]
        exact p.asHomogeneousIdeal.isHomogeneous (n * d) hx }
  isPrime := p.isPrime.comap (GradedRing.veroneseSubring 𝒜 d).subtype
  not_irrelevant_le hle := by
    obtain ⟨m, hm, f, hf, hfp⟩ := p.exists_le_mem_notMem 1
    have hfd : f ^ d ∈ 𝒜 (m * d) := by
      simpa only [smul_eq_mul, mul_comm d] using SetLike.pow_mem_graded d hf
    exact hfp (p.isPrime.mem_of_pow_mem d (hle (HomogeneousIdeal.mem_irrelevant_of_mem
      (GradedRing.veroneseGrade 𝒜 d) (x := ⟨f ^ d, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 hfd⟩)
      hm hfd)))

@[simp, grind =] theorem mem_veroneseContract_iff (p : ProjectiveSpectrum 𝒜)
    (x : GradedRing.veroneseSubring 𝒜 d) :
    x ∈ (veroneseContract 𝒜 d p).asHomogeneousIdeal ↔ (x : A) ∈ p.asHomogeneousIdeal := Iff.rfl

/-- Linear reformulation: `a^d ∈ 𝔮 ↔ ∀ k, ∀ c ∈ A_k, d ∣ i + k → a * c ∈ 𝔮` (`a ∈ A_i`). -/
theorem pow_mem_veronese_iff_forall_mul_mem
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    (⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ : GradedRing.veroneseSubring 𝒜 d) ∈
      q.asHomogeneousIdeal ↔
      ∀ (k : ℕ) (c : A) (hc : c ∈ 𝒜 k) (hdiv : d ∣ i + k),
        (⟨a * c, GradedRing.mem_veroneseSubring_of_mem_of_dvd 𝒜
          (SetLike.mul_mem_graded ha hc) hdiv⟩ : GradedRing.veroneseSubring 𝒜 d) ∈
          q.asHomogeneousIdeal := by
  have hd : 0 < d := NeZero.pos d
  refine ⟨fun had k c hc hdiv ↦ q.isPrime.mem_of_pow_mem d ?_, fun hall ↦ ?_⟩
  · rw [show (⟨a * c, _⟩ : GradedRing.veroneseSubring 𝒜 d) ^ d =
      ⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ *
        ⟨c ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hc⟩ from
      Subtype.ext (by rw [(GradedRing.veroneseSubring 𝒜 d).coe_pow, Subring.coe_mul, mul_pow])]
    exact Ideal.mul_mem_right _ _ (HomogeneousIdeal.mem_iff.mpr had)
  · have hk : a ^ (d - 1) ∈ 𝒜 ((d - 1) * i) := by
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded (d - 1) ha
    have hsum : i + (d - 1) * i = d * i := by
      calc i + (d - 1) * i = 1 * i + (d - 1) * i := by rw [one_mul]
        _ = (1 + (d - 1)) * i := (add_mul 1 (d - 1) i).symm
        _ = d * i := by rw [Nat.add_sub_of_le hd]
    have hdiv : d ∣ i + (d - 1) * i := hsum ▸ dvd_mul_right d i
    have heq : (⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ :
        GradedRing.veroneseSubring 𝒜 d) =
        ⟨a * a ^ (d - 1), GradedRing.mem_veroneseSubring_of_mem_of_dvd 𝒜
          (SetLike.mul_mem_graded ha hk) hdiv⟩ := Subtype.ext <| by
      change a ^ d = a * a ^ (d - 1); conv_lhs => rw [← Nat.add_sub_of_le hd, add_comm, pow_succ']
    exact heq ▸ hall ((d - 1) * i) (a ^ (d - 1)) hk hdiv

omit [NeZero d] in
private lemma veroneseLift_pow_congr {i : ℕ} {a b : A} (hab : a = b) (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 i) :
    (⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ : GradedRing.veroneseSubring 𝒜 d) =
      ⟨b ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hb⟩ := Subtype.ext (congrArg (· ^ d) hab)

private lemma veroneseLift_zero_pow {i : ℕ} {x : A} (hx : x = 0) (hxA : x ∈ 𝒜 i) :
    (⟨x ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hxA⟩ : GradedRing.veroneseSubring 𝒜 d) = 0 := by
  apply Subtype.ext; change x ^ d = 0; rw [hx, zero_pow (NeZero.ne d)]

private lemma veroneseLift_add_aux (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))
    {x y : A}
    (hx : ∀ i, (⟨(decompose 𝒜 x i : A) ^ d,
      GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 x i).2⟩ :
        GradedRing.veroneseSubring 𝒜 d) ∈ q.asHomogeneousIdeal)
    (hy : ∀ i, (⟨(decompose 𝒜 y i : A) ^ d,
      GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 y i).2⟩ :
        GradedRing.veroneseSubring 𝒜 d) ∈ q.asHomogeneousIdeal) (i : ℕ) :
    (⟨(decompose 𝒜 (x + y) i : A) ^ d,
      GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 (x + y) i).2⟩ :
        GradedRing.veroneseSubring 𝒜 d) ∈ q.asHomogeneousIdeal := by
  have hsum_mem : (decompose 𝒜 x i : A) + (decompose 𝒜 y i : A) ∈ 𝒜 i :=
    add_mem (decompose 𝒜 x i).2 (decompose 𝒜 y i).2
  rw [veroneseLift_pow_congr 𝒜 d (by rw [← GradedRing.proj_apply, map_add,
      GradedRing.proj_apply, GradedRing.proj_apply]) (decompose 𝒜 (x + y) i).2 hsum_mem,
    pow_mem_veronese_iff_forall_mul_mem 𝒜 d q hsum_mem]; intro k c hc hdiv
  have hx' := (pow_mem_veronese_iff_forall_mul_mem 𝒜 d q (decompose 𝒜 x i).2).mp (hx i) k c hc hdiv
  have hy' := (pow_mem_veronese_iff_forall_mul_mem 𝒜 d q (decompose 𝒜 y i).2).mp (hy i) k c hc hdiv
  rw [show (⟨((decompose 𝒜 x i : A) + (decompose 𝒜 y i : A)) * c, _⟩ :
      GradedRing.veroneseSubring 𝒜 d) =
    ⟨(decompose 𝒜 x i : A) * c, GradedRing.mem_veroneseSubring_of_mem_of_dvd 𝒜
      (SetLike.mul_mem_graded (decompose 𝒜 x i).2 hc) hdiv⟩ +
      ⟨(decompose 𝒜 y i : A) * c, GradedRing.mem_veroneseSubring_of_mem_of_dvd 𝒜
        (SetLike.mul_mem_graded (decompose 𝒜 y i).2 hc) hdiv⟩ from Subtype.ext (add_mul _ _ _)]
  exact q.asHomogeneousIdeal.add_mem hx' hy'

private noncomputable def veroneseLiftIdeal
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) : HomogeneousIdeal 𝒜 where
  carrier := {x : A | ∀ i : ℕ,
    (⟨(decompose 𝒜 x i : A) ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 x i).2⟩ :
      GradedRing.veroneseSubring 𝒜 d) ∈ q.asHomogeneousIdeal}
  zero_mem' i := by
    rw [veroneseLift_zero_pow 𝒜 d (by simp) (decompose 𝒜 (0 : A) i).2]
    exact q.asHomogeneousIdeal.zero_mem
  add_mem' hx hy := veroneseLift_add_aux 𝒜 d q hx hy
  smul_mem' r {x} hx := by
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero =>
      intro i; rw [veroneseLift_zero_pow 𝒜 d (by simp) (decompose 𝒜 ((0 : A) • x) i).2]
      exact q.asHomogeneousIdeal.zero_mem
    | @homogeneous j r =>
      intro i; rw [smul_eq_mul]; by_cases hji : j ≤ i
      · have hmul : (decompose 𝒜 ((r : A) * x) i : A) = (r : A) * (decompose 𝒜 x (i - j) : A) := by
          conv_lhs => rw [← Nat.add_sub_of_le hji]
          exact coe_decompose_mul_add_of_left_mem 𝒜 r.2
        rw [show (⟨(decompose 𝒜 ((r : A) * x) i : A) ^ d, _⟩ : GradedRing.veroneseSubring 𝒜 d) =
          ⟨(r : A) ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 r.2⟩ *
            ⟨(decompose 𝒜 x (i - j) : A) ^ d,
              GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 x (i - j)).2⟩ from
          Subtype.ext (by change _ ^ d = _ * _; rw [hmul, mul_pow]), ← HomogeneousIdeal.mem_iff]
        exact Ideal.mul_mem_left _ _ (hx (i - j))
      · rw [veroneseLift_zero_pow 𝒜 d (by
          rw [decompose_mul, decompose_coe, coe_of_mul_apply_of_not_le]; exact hji)
          (decompose 𝒜 ((r : A) * x) i).2]
        exact q.asHomogeneousIdeal.zero_mem
    | add _ _ hu hv => rw [add_smul]; exact veroneseLift_add_aux 𝒜 d q hu hv
  is_homogeneous' i x hx j := by
    by_cases hij : i = j
    · subst hij
      rw [veroneseLift_pow_congr 𝒜 d (decompose_of_mem_same 𝒜 (decompose 𝒜 x i).2)
        (decompose 𝒜 (decompose 𝒜 x i : A) i).2 (decompose 𝒜 x i).2]; exact hx i
    · rw [veroneseLift_zero_pow 𝒜 d (decompose_of_mem_ne 𝒜 (decompose 𝒜 x i).2 hij)
        (decompose 𝒜 (decompose 𝒜 x i : A) j).2]
      exact q.asHomogeneousIdeal.zero_mem

private lemma mem_veroneseLiftIdeal_of_mem (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))
    {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    a ∈ veroneseLiftIdeal 𝒜 d q ↔
      (⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ : GradedRing.veroneseSubring 𝒜 d) ∈
        q.asHomogeneousIdeal := by
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · rw [veroneseLift_pow_congr 𝒜 d (decompose_of_mem_same 𝒜 ha).symm ha (decompose 𝒜 a i).2]
    exact h i
  · by_cases hij : i = j
    · subst hij
      rwa [veroneseLift_pow_congr 𝒜 d (decompose_of_mem_same 𝒜 ha) (decompose 𝒜 a i).2 ha]
    · rw [veroneseLift_zero_pow 𝒜 d (decompose_of_mem_ne 𝒜 ha hij) (decompose 𝒜 a j).2]
      exact q.asHomogeneousIdeal.zero_mem

/-- Root-lifting of `𝔮 ∈ Proj(A^{(d)})` to `Proj(A)`: `𝔭_𝔮 = {x ∈ A | ∀ i, proj_i(x)^d ∈ 𝔮}`. -/
noncomputable def veroneseLift (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := veroneseLiftIdeal 𝒜 d q
  isPrime := (veroneseLiftIdeal 𝒜 d q).isHomogeneous.isPrime_of_homogeneous_mem_or_mem
    (fun htop ↦ by
      have h1_ideal : (1 : A) ∈ (veroneseLiftIdeal 𝒜 d q).toIdeal := htop.symm ▸ Submodule.mem_top
      have h1q := (mem_veroneseLiftIdeal_of_mem 𝒜 d q SetLike.GradedOne.one_mem).mp
        (HomogeneousIdeal.mem_iff.mpr h1_ideal)
      rw [show (⟨(1 : A) ^ d, _⟩ : GradedRing.veroneseSubring 𝒜 d) = 1 from
        Subtype.ext (one_pow d), ← HomogeneousIdeal.mem_iff] at h1q
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1q))
    (fun {a b} ⟨ia, hia⟩ ⟨ib, hib⟩ hab ↦ by
      rw [HomogeneousIdeal.mem_iff] at hab ⊢; rw [HomogeneousIdeal.mem_iff]
      rw [mem_veroneseLiftIdeal_of_mem 𝒜 d q (SetLike.mul_mem_graded hia hib)] at hab
      rw [mem_veroneseLiftIdeal_of_mem 𝒜 d q hia, mem_veroneseLiftIdeal_of_mem 𝒜 d q hib]
      rw [show (⟨(a * b) ^ d, _⟩ : GradedRing.veroneseSubring 𝒜 d) =
        ⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hia⟩ *
          ⟨b ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hib⟩ from
        Subtype.ext (mul_pow a b d), ← HomogeneousIdeal.mem_iff] at hab
      exact q.isPrime.mem_or_mem hab)
  not_irrelevant_le hle := by
    obtain ⟨m, hm, g, hg, hgq⟩ := q.exists_le_mem_notMem 1
    have hgA : (g : A) ∈ 𝒜 (m * d) := (GradedRing.mem_veroneseGrade_iff 𝒜).mp hg
    have hglift := (mem_veroneseLiftIdeal_of_mem 𝒜 d q hgA).mp
      (hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (Nat.mul_pos hm (NeZero.pos d)) hgA))
    rw [show (⟨(g : A) ^ d, _⟩ : GradedRing.veroneseSubring 𝒜 d) = g ^ d from
      Subtype.ext ((GradedRing.veroneseSubring 𝒜 d).coe_pow g d).symm] at hglift
    exact hgq (q.isPrime.mem_of_pow_mem d hglift)

@[simp, grind =] theorem mem_veroneseLift_iff
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) (x : A) :
    x ∈ (veroneseLift 𝒜 d q).asHomogeneousIdeal ↔ ∀ i : ℕ, (⟨(decompose 𝒜 x i : A) ^ d,
      GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 x i).2⟩ :
        GradedRing.veroneseSubring 𝒜 d) ∈ q.asHomogeneousIdeal := Iff.rfl

/-- Homogeneous membership in `veroneseLift 𝒜 d q` is tested by the `d`-th power in `q`. -/
theorem mem_veroneseLift_iff_of_mem (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))
    {i : ℕ} {a : A} (ha : a ∈ 𝒜 i) :
    a ∈ (veroneseLift 𝒜 d q).asHomogeneousIdeal ↔
      (⟨a ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 ha⟩ : GradedRing.veroneseSubring 𝒜 d) ∈
        q.asHomogeneousIdeal := mem_veroneseLiftIdeal_of_mem 𝒜 d q ha

/-- Contracting `veroneseLift 𝒜 d q` recovers `q`. -/
@[simp] theorem veroneseContract_veroneseLift
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    veroneseContract 𝒜 d (veroneseLift 𝒜 d q) = q := by
  apply ProjectiveSpectrum.ext; apply HomogeneousIdeal.ext'; intro n g hg
  have hgA : (g : A) ∈ 𝒜 (n * d) := (GradedRing.mem_veroneseGrade_iff 𝒜).mp hg
  rw [mem_veroneseContract_iff, mem_veroneseLift_iff_of_mem 𝒜 d q hgA,
    show (⟨(g : A) ^ d, _⟩ : GradedRing.veroneseSubring 𝒜 d) = g ^ d from
      Subtype.ext ((GradedRing.veroneseSubring 𝒜 d).coe_pow g d).symm]
  exact q.isPrime.pow_mem_iff_mem d (NeZero.pos d)

/-- Lifting `veroneseContract 𝒜 d p` recovers `p`. -/
@[simp] theorem veroneseLift_veroneseContract (p : ProjectiveSpectrum 𝒜) :
    veroneseLift 𝒜 d (veroneseContract 𝒜 d p) = p := by
  apply ProjectiveSpectrum.ext; apply HomogeneousIdeal.ext'; intro i a ha
  rw [mem_veroneseLift_iff_of_mem 𝒜 d _ ha, mem_veroneseContract_iff]
  exact p.isPrime.pow_mem_iff_mem d (NeZero.pos d)

/-- `veroneseLift 𝒜 d q` is the unique `p ∈ Proj(A)` with `veroneseContract 𝒜 d p = q`. -/
theorem veroneseLift_unique (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))
    {p : ProjectiveSpectrum 𝒜} (hp : veroneseContract 𝒜 d p = q) : p = veroneseLift 𝒜 d q := by
  rw [← hp, veroneseLift_veroneseContract]

/-- Zariski homeomorphism `υ_d : Proj(A^{(d)}) ≃ₜ Proj(A)` (`[NeZero d]`). -/
noncomputable def veroneseHomeomorph :
    ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d) ≃ₜ ProjectiveSpectrum 𝒜 :=
  { toFun := veroneseLift 𝒜 d, invFun := veroneseContract 𝒜 d
    left_inv := veroneseContract_veroneseLift 𝒜 d, right_inv := veroneseLift_veroneseContract 𝒜 d
    continuous_toFun := (isTopologicalBasis_basic_opens 𝒜).continuous_iff.mpr <| by
      rintro _ ⟨f, rfl⟩
      rw [show veroneseLift 𝒜 d ⁻¹' (basicOpen 𝒜 f : Set (ProjectiveSpectrum 𝒜)) =
        ⋃ i : ℕ, (basicOpen (GradedRing.veroneseGrade 𝒜 d) ⟨(decompose 𝒜 f i : A) ^ d,
          GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 f i).2⟩ : Set _) by
        ext q; simp only [Set.mem_preimage, mem_coe_basicOpen, mem_veroneseLift_iff, not_forall,
          Set.mem_iUnion]]
      exact isOpen_iUnion fun _ ↦ isOpen_basicOpen _
    continuous_invFun :=
      (isTopologicalBasis_basic_opens (GradedRing.veroneseGrade 𝒜 d)).continuous_iff.mpr <| by
        rintro _ ⟨g, rfl⟩
        have heq : veroneseContract 𝒜 d ⁻¹'
            (basicOpen (GradedRing.veroneseGrade 𝒜 d) g : Set _) = (basicOpen 𝒜 (g : A) : Set _) :=
          by ext p; simp only [Set.mem_preimage, mem_coe_basicOpen, mem_veroneseContract_iff]
        rw [heq]; exact isOpen_basicOpen 𝒜 }

@[simp, grind =] theorem veroneseHomeomorph_apply
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    veroneseHomeomorph 𝒜 d q = veroneseLift 𝒜 d q := (rfl)

@[simp, grind =] theorem veroneseHomeomorph_symm_apply (p : ProjectiveSpectrum 𝒜) :
    (veroneseHomeomorph 𝒜 d).symm p = veroneseContract 𝒜 d p := (rfl)

/-- For every homogeneous `f ∈ A_m`, `υ_d⁻¹(D_+(f)) = D_+(f^d)`. -/
theorem veroneseHomeomorph_preimage_basicOpen {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) :
    veroneseHomeomorph 𝒜 d ⁻¹' (basicOpen 𝒜 f : Set (ProjectiveSpectrum 𝒜)) =
      (basicOpen (GradedRing.veroneseGrade 𝒜 d) ⟨f ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 hf⟩ :
        Set (ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))) := by
  ext q; simp only [Set.mem_preimage, mem_coe_basicOpen, veroneseHomeomorph_apply,
    mem_veroneseLift_iff_of_mem 𝒜 d q hf]

/-- For every `g ∈ A^{(d)}`, `υ_d(D_+(g)) = D_+(g)`. -/
theorem veroneseHomeomorph_image_basicOpen (g : GradedRing.veroneseSubring 𝒜 d) :
    veroneseHomeomorph 𝒜 d ''
      (basicOpen (GradedRing.veroneseGrade 𝒜 d) g :
        Set (ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))) =
      (basicOpen 𝒜 (g : A) : Set (ProjectiveSpectrum 𝒜)) := by
  ext p; rw [(veroneseHomeomorph 𝒜 d).image_eq_preimage_symm]
  simp only [Set.mem_preimage, veroneseHomeomorph_symm_apply, mem_coe_basicOpen,
    mem_veroneseContract_iff]

@[simp] theorem opens_comap_veroneseHomeomorph_basicOpen (m : ℕ) (f : 𝒜 m) :
    TopologicalSpace.Opens.comap (veroneseHomeomorph 𝒜 d : C(_, _)) (basicOpen 𝒜 (f : A)) =
      basicOpen (GradedRing.veroneseGrade 𝒜 d)
        ⟨(f : A) ^ d, GradedRing.pow_mem_veroneseSubring 𝒜 f.2⟩ :=
  SetLike.coe_injective (veroneseHomeomorph_preimage_basicOpen 𝒜 d f.2)

@[simp] theorem opens_comap_veroneseHomeomorph_symm_basicOpen (g : GradedRing.veroneseSubring 𝒜 d) :
    TopologicalSpace.Opens.comap ((veroneseHomeomorph 𝒜 d).symm : C(_, _))
        (basicOpen (GradedRing.veroneseGrade 𝒜 d) g) = basicOpen 𝒜 (g : A) := by
  ext p; change (veroneseHomeomorph 𝒜 d).symm p ∈ basicOpen _ g ↔ p ∈ basicOpen 𝒜 (g : A)
  rw [veroneseHomeomorph_symm_apply, mem_basicOpen, mem_basicOpen, mem_veroneseContract_iff]
end VeroneseHomeomorph
end ProjectiveSpectrum
namespace HomogeneousLocalization
section VeroneseLocalization
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ)
private def veroneseNumDenMap {S : Submonoid (GradedRing.veroneseSubring 𝒜 d)}
    {T : Submonoid A} (hST : ∀ s ∈ S, (s : A) ∈ T)
    (c : NumDenSameDeg (GradedRing.veroneseGrade 𝒜 d) S) : NumDenSameDeg 𝒜 T :=
  ⟨c.deg * d, ⟨(c.num.1 : A), (GradedRing.mem_veroneseGrade_iff 𝒜).mp c.num.2⟩,
    ⟨(c.den.1 : A), (GradedRing.mem_veroneseGrade_iff 𝒜).mp c.den.2⟩, hST c.den.1 c.den_mem⟩

private noncomputable def veroneseLocalizationFun
    {S : Submonoid (GradedRing.veroneseSubring 𝒜 d)} {T : Submonoid A}
    (hST : ∀ s ∈ S, (s : A) ∈ T)
    (x : HomogeneousLocalization (GradedRing.veroneseGrade 𝒜 d) S) :
    HomogeneousLocalization 𝒜 T :=
  Quotient.liftOn' x (fun c ↦ HomogeneousLocalization.mk (veroneseNumDenMap 𝒜 d hST c))
    fun c₁ c₂ h ↦ by
      apply HomogeneousLocalization.val_injective T
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      have h' : Localization.mk c₁.num.1 ⟨c₁.den.1, c₁.den_mem⟩ =
          Localization.mk c₂.num.1 ⟨c₂.den.1, c₂.den_mem⟩ := h
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h' ⊢
      rcases h' with ⟨⟨s, hsS⟩, hs⟩; exact ⟨⟨(s : A), hST s hsS⟩, congrArg Subtype.val hs⟩

private lemma val_veroneseLocalizationFun_mk
    {S : Submonoid (GradedRing.veroneseSubring 𝒜 d)} {T : Submonoid A}
    (hST : ∀ s ∈ S, (s : A) ∈ T) (c : NumDenSameDeg (GradedRing.veroneseGrade 𝒜 d) S) :
    (veroneseLocalizationFun 𝒜 d hST (HomogeneousLocalization.mk c)).val =
      Localization.mk (c.num.1 : A) ⟨(c.den.1 : A), hST c.den.1 c.den_mem⟩ := rfl

private lemma mem_powers_coe (g : GradedRing.veroneseSubring 𝒜 d) :
    ∀ s ∈ Submonoid.powers g, (s : A) ∈ Submonoid.powers (g : A) := by
  rintro s ⟨k, rfl⟩; exact ⟨k, ((GradedRing.veroneseSubring 𝒜 d).coe_pow g k).symm⟩
section NeZero
variable [NeZero d]
private noncomputable def veroneseLocalizationRingHom
    {S : Submonoid (GradedRing.veroneseSubring 𝒜 d)} {T : Submonoid A}
    (hST : ∀ s ∈ S, (s : A) ∈ T) :
    HomogeneousLocalization (GradedRing.veroneseGrade 𝒜 d) S →+* HomogeneousLocalization 𝒜 T :=
  { toFun := veroneseLocalizationFun 𝒜 d hST
    map_zero' := HomogeneousLocalization.val_injective T <| by
      rw [← HomogeneousLocalization.mk_zero, val_veroneseLocalizationFun_mk,
        HomogeneousLocalization.val_zero]; exact Localization.mk_zero _
    map_one' := HomogeneousLocalization.val_injective T <| by
      rw [← HomogeneousLocalization.mk_one, val_veroneseLocalizationFun_mk,
        HomogeneousLocalization.val_one]; exact Localization.mk_one
    map_add' := fun x y ↦ by
      obtain ⟨c₁, rfl⟩ := HomogeneousLocalization.mk_surjective x
      obtain ⟨c₂, rfl⟩ := HomogeneousLocalization.mk_surjective y
      refine HomogeneousLocalization.val_injective T ?_
      rw [← HomogeneousLocalization.mk_add, val_veroneseLocalizationFun_mk,
        HomogeneousLocalization.val_add, val_veroneseLocalizationFun_mk,
        val_veroneseLocalizationFun_mk, Localization.add_mk]; rfl
    map_mul' := fun x y ↦ by
      obtain ⟨c₁, rfl⟩ := HomogeneousLocalization.mk_surjective x
      obtain ⟨c₂, rfl⟩ := HomogeneousLocalization.mk_surjective y
      refine HomogeneousLocalization.val_injective T ?_
      rw [← HomogeneousLocalization.mk_mul, val_veroneseLocalizationFun_mk,
        HomogeneousLocalization.val_mul, val_veroneseLocalizationFun_mk,
        val_veroneseLocalizationFun_mk, Localization.mk_mul]; rfl }

private lemma val_veroneseLocalizationRingHom_mk
    {S : Submonoid (GradedRing.veroneseSubring 𝒜 d)} {T : Submonoid A}
    (hST : ∀ s ∈ S, (s : A) ∈ T) (c : NumDenSameDeg (GradedRing.veroneseGrade 𝒜 d) S) :
    (veroneseLocalizationRingHom 𝒜 d hST (HomogeneousLocalization.mk c)).val =
      Localization.mk (c.num.1 : A) ⟨(c.den.1 : A), hST c.den.1 c.den_mem⟩ := rfl

private lemma bijective_veroneseAwayRingHom {m : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    Function.Bijective (veroneseLocalizationRingHom 𝒜 d (mem_powers_coe 𝒜 d g)) := by
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨c₁, rfl⟩ := HomogeneousLocalization.mk_surjective x
    obtain ⟨c₂, rfl⟩ := HomogeneousLocalization.mk_surjective y
    apply HomogeneousLocalization.val_injective (Submonoid.powers g)
    replace hxy := congrArg HomogeneousLocalization.val hxy
    rw [val_veroneseLocalizationRingHom_mk, val_veroneseLocalizationRingHom_mk] at hxy
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy ⊢
    rcases hxy with ⟨⟨_, k, rfl⟩, hs⟩; exact ⟨⟨g ^ k, k, rfl⟩, Subtype.ext hs⟩
  · have hgA : (g : A) ∈ 𝒜 (m * d) := (GradedRing.mem_veroneseGrade_iff 𝒜).mp hg
    obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hgA z
    have ha' : a ∈ 𝒜 ((k * m) * d) := by simpa only [smul_eq_mul, mul_assoc] using ha
    let aV : GradedRing.veroneseSubring 𝒜 d := ⟨a, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 ha'⟩
    have haV : aV ∈ GradedRing.veroneseGrade 𝒜 d (k • m) := by
      rw [GradedRing.mem_veroneseGrade_iff]; simpa only [smul_eq_mul] using ha'
    refine ⟨Away.mk (GradedRing.veroneseGrade 𝒜 d) hg k aV haV,
      HomogeneousLocalization.val_injective (Submonoid.powers (g : A)) ?_⟩
    rw [Away.mk, val_veroneseLocalizationRingHom_mk, Away.val_mk]
    exact congrArg (Localization.mk a) (Subtype.ext ((GradedRing.veroneseSubring 𝒜 d).coe_pow g k))

/-- Canonical ring isomorphism `(A^{(d)})_{(g)} ≃+* A_{(g)}` (`m ≥ 0`, `[NeZero d]`). -/
noncomputable def veroneseAwayRingEquiv {m : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m) :
    Away (GradedRing.veroneseGrade 𝒜 d) g ≃+* Away 𝒜 (g : A) :=
  RingEquiv.ofBijective (veroneseLocalizationRingHom 𝒜 d (mem_powers_coe 𝒜 d g))
    (bijective_veroneseAwayRingHom 𝒜 d g hg)

@[simp] theorem veroneseAwayRingEquiv_mk {m : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m)
    (k : ℕ) (a : GradedRing.veroneseSubring 𝒜 d) (ha : a ∈ GradedRing.veroneseGrade 𝒜 d (k • m)) :
    veroneseAwayRingEquiv 𝒜 d g hg (Away.mk (GradedRing.veroneseGrade 𝒜 d) hg k a ha) =
      Away.mk 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg) k (a : A)
        (by simpa only [smul_eq_mul, mul_assoc] using
          (GradedRing.mem_veroneseGrade_iff 𝒜).mp ha) :=
  HomogeneousLocalization.val_injective (Submonoid.powers (g : A)) <| by
    change (veroneseLocalizationRingHom 𝒜 d _ (Away.mk _ hg k a ha)).val = _
    rw [Away.mk, val_veroneseLocalizationRingHom_mk, Away.val_mk]
    exact congrArg (Localization.mk _) (Subtype.ext ((GradedRing.veroneseSubring 𝒜 d).coe_pow g k))

@[simp] theorem veroneseAwayRingEquiv_symm_mk {m : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m)
    (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k • (m * d))) :
    (veroneseAwayRingEquiv 𝒜 d g hg).symm
        (Away.mk 𝒜 ((GradedRing.mem_veroneseGrade_iff 𝒜).mp hg) k a ha) =
      Away.mk (GradedRing.veroneseGrade 𝒜 d) hg k
        ⟨a, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 (n := k * m)
          (by simpa only [smul_eq_mul, mul_assoc] using ha)⟩
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mpr
          (show a ∈ 𝒜 ((k • m) * d) by simpa only [smul_eq_mul, mul_assoc] using ha)) :=
  (veroneseAwayRingEquiv 𝒜 d g hg).injective (by
    rw [RingEquiv.apply_symm_apply, veroneseAwayRingEquiv_mk])

@[simp] theorem veroneseAwayRingEquiv_fromZeroRingHom {m : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg : g ∈ GradedRing.veroneseGrade 𝒜 d m)
    (r : GradedRing.veroneseGrade 𝒜 d 0) :
    veroneseAwayRingEquiv 𝒜 d g hg
        (fromZeroRingHom (GradedRing.veroneseGrade 𝒜 d) (Submonoid.powers g) r) =
      fromZeroRingHom 𝒜 (Submonoid.powers (g : A)) (GradedRing.veroneseZeroRingEquiv 𝒜 d r) :=
  HomogeneousLocalization.val_injective (Submonoid.powers (g : A)) (rfl)

theorem veroneseAwayRingEquiv_congr_deg {m₁ m₂ : ℕ}
    (g : GradedRing.veroneseSubring 𝒜 d) (hg₁ : g ∈ GradedRing.veroneseGrade 𝒜 d m₁)
    (hg₂ : g ∈ GradedRing.veroneseGrade 𝒜 d m₂) :
    veroneseAwayRingEquiv 𝒜 d g hg₁ = veroneseAwayRingEquiv 𝒜 d g hg₂ :=
  RingEquiv.ext fun _ ↦ rfl

/-- Inclusion of `𝔮.primeCompl` into `(𝔭_𝔮).primeCompl`. -/
theorem mem_primeCompl_veroneseLift (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    ∀ s ∈ q.asHomogeneousIdeal.toIdeal.primeCompl,
      (s : A) ∈ (ProjectiveSpectrum.veroneseLift 𝒜 d q).asHomogeneousIdeal.toIdeal.primeCompl := by
  intro s hs hmem
  have hmem' : s ∈ (ProjectiveSpectrum.veroneseContract 𝒜 d
      (ProjectiveSpectrum.veroneseLift 𝒜 d q)).asHomogeneousIdeal := hmem
  rw [ProjectiveSpectrum.veroneseContract_veroneseLift 𝒜 d q] at hmem'; exact hs hmem'

private lemma bijective_veroneseAtPrimeRingHom
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    Function.Bijective (veroneseLocalizationRingHom 𝒜 d (mem_primeCompl_veroneseLift 𝒜 d q)) := by
  have hd : 0 < d := NeZero.pos d
  let p := ProjectiveSpectrum.veroneseLift 𝒜 d q
  refine ⟨?_, fun z ↦ ?_⟩
  · intro x y hxy
    obtain ⟨c₁, rfl⟩ := HomogeneousLocalization.mk_surjective x
    obtain ⟨c₂, rfl⟩ := HomogeneousLocalization.mk_surjective y
    apply HomogeneousLocalization.val_injective q.asHomogeneousIdeal.toIdeal.primeCompl
    replace hxy := congrArg HomogeneousLocalization.val hxy
    rw [val_veroneseLocalizationRingHom_mk, val_veroneseLocalizationRingHom_mk] at hxy
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy ⊢
    rcases hxy with ⟨⟨t, htp⟩, ht⟩
    obtain ⟨j, hj⟩ : ∃ j, (decompose 𝒜 t j : A) ∉ p.asHomogeneousIdeal := by
      by_contra! hall; exact htp ((p.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).mpr hall)
    have ht_hom : (decompose 𝒜 t j : A) * ((c₂.den.1 : A) * (c₁.num.1 : A)) =
        (decompose 𝒜 t j : A) * ((c₁.den.1 : A) * (c₂.num.1 : A)) := by
      rw [← coe_decompose_mul_add_of_right_mem 𝒜 (SetLike.mul_mem_graded
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mp c₂.den.2)
        ((GradedRing.mem_veroneseGrade_iff 𝒜).mp c₁.num.2)), ht,
        coe_decompose_mul_add_of_right_mem 𝒜 (add_comm (c₁.deg * d) (c₂.deg * d) ▸
          SetLike.mul_mem_graded ((GradedRing.mem_veroneseGrade_iff 𝒜).mp c₁.den.2)
            ((GradedRing.mem_veroneseGrade_iff 𝒜).mp c₂.num.2))]
    refine ⟨⟨⟨(decompose 𝒜 t j : A) ^ d,
        GradedRing.pow_mem_veroneseSubring 𝒜 (decompose 𝒜 t j).2⟩, fun htd ↦
      hj ((ProjectiveSpectrum.mem_veroneseLift_iff_of_mem 𝒜 d q (decompose 𝒜 t j).2).mpr htd)⟩,
      Subtype.ext ?_⟩
    change (decompose 𝒜 t j : A) ^ d * ((c₂.den.1 : A) * (c₁.num.1 : A)) =
      (decompose 𝒜 t j : A) ^ d * ((c₁.den.1 : A) * (c₂.num.1 : A))
    have hsplit : (decompose 𝒜 t j : A) ^ d =
        (decompose 𝒜 t j : A) ^ (d - 1) * (decompose 𝒜 t j : A) := by
      conv_lhs => rw [← Nat.add_sub_of_le hd, add_comm, pow_succ]
    rw [hsplit, mul_assoc, ht_hom, ← mul_assoc]
  · obtain ⟨⟨n, ⟨u, hu⟩, ⟨v, hv⟩, hvp⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    have huv : u * v ^ (d - 1) ∈ 𝒜 (n * d) := by
      have hv' : v ^ (d - 1) ∈ 𝒜 ((d - 1) * n) := by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded (d - 1) hv
      have hsum : n + (d - 1) * n = n * d := by
        calc n + (d - 1) * n = 1 * n + (d - 1) * n := by rw [one_mul]
          _ = (1 + (d - 1)) * n := (add_mul 1 (d - 1) n).symm
          _ = d * n := by rw [Nat.add_sub_of_le hd]
          _ = n * d := mul_comm d n
      exact hsum ▸ SetLike.mul_mem_graded hu hv'
    have hvd : v ^ d ∈ 𝒜 (n * d) := by
      simpa only [smul_eq_mul, mul_comm d] using SetLike.pow_mem_graded d hv
    refine ⟨HomogeneousLocalization.mk ⟨n,
      ⟨⟨u * v ^ (d - 1), GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 huv⟩, huv⟩,
      ⟨⟨v ^ d, GradedRing.mem_veroneseSubring_of_mem_mul 𝒜 hvd⟩, hvd⟩, fun hmem ↦
      hvp ((ProjectiveSpectrum.mem_veroneseLift_iff_of_mem 𝒜 d q hv).mpr hmem)⟩, ?_⟩
    apply HomogeneousLocalization.val_injective p.asHomogeneousIdeal.toIdeal.primeCompl
    rw [val_veroneseLocalizationRingHom_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩; change (1 : A) * (v * (u * v ^ (d - 1))) = 1 * (v ^ d * u)
    have hvpow : v * v ^ (d - 1) = v ^ d := by
      conv_rhs => rw [← Nat.add_sub_of_le hd, add_comm, pow_succ']
    rw [one_mul, one_mul, mul_left_comm v u, hvpow, mul_comm]

/-- Canonical stalk local-ring isomorphism `(A^{(d)})_{(𝔮)} ≃+* A_{(𝔭_𝔮)}` (`[NeZero d]`). -/
noncomputable def veroneseAtPrimeRingEquiv
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d)) :
    AtPrime (GradedRing.veroneseGrade 𝒜 d) q.asHomogeneousIdeal.toIdeal ≃+*
      AtPrime 𝒜 (ProjectiveSpectrum.veroneseLift 𝒜 d q).asHomogeneousIdeal.toIdeal :=
  RingEquiv.ofBijective (veroneseLocalizationRingHom 𝒜 d (mem_primeCompl_veroneseLift 𝒜 d q))
    (bijective_veroneseAtPrimeRingHom 𝒜 d q)

@[simp] theorem val_veroneseAtPrimeRingEquiv_mk
    (q : ProjectiveSpectrum (GradedRing.veroneseGrade 𝒜 d))
    (c : NumDenSameDeg (GradedRing.veroneseGrade 𝒜 d) q.asHomogeneousIdeal.toIdeal.primeCompl) :
    (veroneseAtPrimeRingEquiv 𝒜 d q (HomogeneousLocalization.mk c)).val =
      Localization.mk (c.num.1 : A)
        ⟨(c.den.1 : A), mem_primeCompl_veroneseLift 𝒜 d q c.den.1 c.den_mem⟩ := (rfl)
end NeZero
end VeroneseLocalization
end HomogeneousLocalization
