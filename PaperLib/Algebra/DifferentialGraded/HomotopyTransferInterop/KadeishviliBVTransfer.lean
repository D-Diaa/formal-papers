module

public import TauCeti.Algebra.Homology.AInfinity.Algebra
public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Basic
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Cohomology
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Massey
public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import PaperLib.Algebra.Homology.CochainContraction.Basic
public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Defs
public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Bracket
public import PaperLib.Algebra.DifferentialGraded.TripleMassey
public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Decomposition
import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Massey
import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Heisenberg
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Kadeishvili–Merkulov Homotopy Transfer, Triple Massey Products, and BV Master Equation
Interoperability under standard Lean axioms: (1) strict DGAs as `A_∞`-algebras & contraction
lifting; (2) GLS weak transfer, associativity up to `m₃`, and minimal Stasheff pentagon; (3) DGA
vs `A_∞` cohomology equivalence & triple Massey products via `m₃`; (4) BV Laplacian `Δ`, derived
Gerstenhaber bracket, and `IsDiffBVAlgebra` cohomology; (5) quantum BV master equation & HPL;
(6) concrete `[Nontrivial]` witnesses over `ℚ`. -/
public section
open CategoryTheory CochainComplex CochainComplex.HomComplex DirectSum TauCeti DifferentialGraded
  Superalgebra
open TauCeti.LinearMap (IsHomogeneous)
open AInfinityAlgebra (TripleMasseyDefiningSystem)
namespace HomologicalAlgebra.AInfinityContractionInterop
/-! ### Section 1: Strict DGAs as Strict `A_∞`-Algebras & Cochain Contraction Lifting -/
section StrictDGA
variable {R A : Type*} [CommRing R]
section AddGrp
variable [AddCommGroup A] [Module R A]
/-- A strict `A_∞`-algebra has vanishing operations `m n` for all `n ≥ 3`. -/
@[expose] def IsStrictAInfinityAlgebra (𝒜 : AInfinityAlgebra R A) : Prop :=
  ∀ n : ℕ, 3 ≤ n → 𝒜.m n = 0
/-- Definitional unfolding of `IsStrictAInfinityAlgebra`. -/
theorem isStrictAInfinityAlgebra_def (𝒜 : AInfinityAlgebra R A) :
    IsStrictAInfinityAlgebra 𝒜 = ∀ n : ℕ, 3 ≤ n → 𝒜.m n = 0 := rfl
/-- Logical characterization of `IsStrictAInfinityAlgebra`. -/
@[simp, grind =] theorem isStrictAInfinityAlgebra_iff {𝒜 : AInfinityAlgebra R A} :
    IsStrictAInfinityAlgebra 𝒜 ↔ ∀ n : ℕ, 3 ≤ n → 𝒜.m n = 0 := Iff.rfl
/-- In a strict `A_∞`-algebra, `m 2` is strictly associative. -/
theorem IsStrictAInfinityAlgebra.m_two_assoc {𝒜 : AInfinityAlgebra R A}
    (hs : IsStrictAInfinityAlgebra 𝒜) (x y z : A) :
    𝒜.m 2 ![𝒜.m 2 ![x, y], z] = 𝒜.m 2 ![x, 𝒜.m 2 ![y, z]] :=
  𝒜.m_two_assoc_of_m_three_eq_zero (hs 3 le_rfl) x y z
end AddGrp
section NonUnital
variable [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜] {d : A →ₗ[R] A}
/-- View a non-unital differential graded algebra as a strict `A_∞`-algebra. -/
noncomputable def nonUnitalDGAToStrictAInfinityAlgebra (h : IsNonUnitalDGAlgebra 𝒜 d) :
    AInfinityAlgebra R A := h.toAInfinityAlgebra
/-- The `A_∞`-algebra associated to a non-unital DGA is strict. -/
theorem isStrictAInfinityAlgebra_nonUnitalDGAToStrictAInfinityAlgebra
    (h : IsNonUnitalDGAlgebra 𝒜 d) :
    IsStrictAInfinityAlgebra (nonUnitalDGAToStrictAInfinityAlgebra h) :=
  fun _ hn ↦ h.toAInfinityAlgebra_m_of_three_le hn
end NonUnital
variable [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
/-- View a unital differential graded algebra as a strict `A_∞`-algebra. -/
@[nolint defsWithUnderscore] noncomputable def dga_to_strictAInfinityAlgebra (h : IsDGAlgebra 𝒜 d)
  : AInfinityAlgebra R A :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
/-- The internal grading of `dga_to_strictAInfinityAlgebra h`. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_grading (h : IsDGAlgebra 𝒜 d) :
    (dga_to_strictAInfinityAlgebra h).grading = InternalGrading.ofDecomposition 𝒜 :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_grading
/-- The unary operation `m 1` of `dga_to_strictAInfinityAlgebra h` is `d`. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_m_one (h : IsDGAlgebra 𝒜 d) (x : Fin 1 → A) :
    (dga_to_strictAInfinityAlgebra h).m 1 x = d (x 0) :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_m_one_apply x
/-- The binary operation `m 2` of `dga_to_strictAInfinityAlgebra h` is multiplication. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_m_two (h : IsDGAlgebra 𝒜 d) (x : Fin 2 → A) :
    (dga_to_strictAInfinityAlgebra h).m 2 x = x 0 * x 1 :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_m_two_apply x
/-- Higher operations `m n` (`n ≥ 3`) of `dga_to_strictAInfinityAlgebra h` vanish. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_m_of_three_le (h : IsDGAlgebra 𝒜 d) {n : ℕ}
    (hn : 3 ≤ n) : (dga_to_strictAInfinityAlgebra h).m n = 0 :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_m_of_three_le hn
/-- The differential of `dga_to_strictAInfinityAlgebra h` equals `d`. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_differential (h : IsDGAlgebra 𝒜 d) :
    (dga_to_strictAInfinityAlgebra h).differential = d :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_differential
/-- The multiplication map of `dga_to_strictAInfinityAlgebra h` equals `LinearMap.mul R A`. -/
@[simp, grind =] theorem dga_to_strictAInfinityAlgebra_mul (h : IsDGAlgebra 𝒜 d) :
    (dga_to_strictAInfinityAlgebra h).mul = LinearMap.mul R A :=
  h.toIsNonUnitalDGAlgebra.toAInfinityAlgebra_mul
/-- Every DGA yields a strict `A_∞`-algebra. -/
theorem isStrictAInfinityAlgebra_dga_to_strictAInfinityAlgebra (h : IsDGAlgebra 𝒜 d) :
    IsStrictAInfinityAlgebra (dga_to_strictAInfinityAlgebra h) :=
  fun _ hn ↦ dga_to_strictAInfinityAlgebra_m_of_three_le h hn
/-- The unit `1 : A` is a strict `A_∞`-unit for `dga_to_strictAInfinityAlgebra h`. -/
theorem dga_to_strictAInfinityAlgebra_strictUnit (h : IsDGAlgebra 𝒜 d) :
    (dga_to_strictAInfinityAlgebra h).StrictUnit 1 := h.strictUnit_one
/-- Convert a morphism of unital DGAs to a strict unital `A_∞`-morphism. -/
noncomputable def dgaHomToStrictAInfinityStrictUnitalHom {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 d} {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) :
    AInfinityStrictUnitalHom (dga_to_strictAInfinityAlgebra_strictUnit hA)
      (dga_to_strictAInfinityAlgebra_strictUnit hB) := f.toAInfinityStrictUnitalHom
/-- Characterization of strict `A_∞`-algebras on a graded algebra `A` as unital DGAs. -/
theorem isStrictAInfinityAlgebra_iff_isDGAlgebra (𝒜' : AInfinityAlgebra R A)
    (hG : 𝒜'.grading = InternalGrading.ofDecomposition 𝒜)
    (hm₂ : ∀ a b : A, 𝒜'.m 2 ![a, b] = a * b) : IsStrictAInfinityAlgebra 𝒜' ↔
      ∃ (d' : A →ₗ[R] A) (h : IsDGAlgebra 𝒜 d'), 𝒜' = dga_to_strictAInfinityAlgebra h :=
  ⟨fun hs ↦ ⟨𝒜'.differential, 𝒜'.isDGAlgebra_differential hG hm₂,
      𝒜'.eq_toAInfinityAlgebra hG hm₂ hs⟩,
   fun ⟨_, h, heq⟩ ↦ heq ▸ isStrictAInfinityAlgebra_dga_to_strictAInfinityAlgebra h⟩
end StrictDGA
section CochainContractionBridge
universe v u
variable {R : Type u} [CommRing R] {K L M : CochainComplex (ModuleCat.{v} R) ℤ}
private theorem ds_ext {f g : (⨁ n : ℤ, K.X n) →ₗ[R] (⨁ n : ℤ, L.X n)}
    (h : ∀ n (x : K.X n), f (of _ n x) = g (of _ n x)) : f = g :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, DirectSum.lof_eq_of] using h n x
private theorem of_hom_d {a b c : ℤ} (h : b = c) (x : K.X a) :
    of (fun k : ℤ ↦ K.X k) b ((K.d a b).hom x) = of (fun k : ℤ ↦ K.X k) c ((K.d a c).hom x) := by
  subst h; rfl
private theorem of_hom_cochain_v {m : ℤ} (c : Cochain K K m) {a b b' : ℤ} (h : b = b')
    (hab : a + m = b) (hab' : a + m = b') (x : K.X a) :
    of (fun k : ℤ ↦ K.X k) b ((c.v a b hab).hom x) =
      of (fun k : ℤ ↦ K.X k) b' ((c.v a b' hab').hom x) := by subst h; rfl
/-- The internal `ℤ`-grading on the total direct sum `⨁ n : ℤ, K.X n` of a cochain complex. -/
noncomputable def cochainTotalGrading (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    InternalGrading R (⨁ n : ℤ, K.X n) ℤ where
  piece n := LinearMap.range (DirectSum.lof R ℤ (fun k ↦ K.X k) n)
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i ↦ Submodule.disjoint_def.mpr fun _ ⟨xi, hxi⟩ hx ↦ ?_, eq_top_iff.mpr fun x _ ↦
      DirectSum.induction_on x (Submodule.zero_mem _)
        (fun i xi ↦ Submodule.mem_iSup_of_mem i ⟨xi, rfl⟩) (fun _ _ ↦ Submodule.add_mem _)⟩
    subst hxi; have hle : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range
        (DirectSum.lof R ℤ (fun k ↦ K.X k) j)) ≤
        LinearMap.ker (DirectSum.component R ℤ (fun k ↦ K.X k) i) :=
      iSup_le fun j ↦ iSup_le fun hj _ ⟨yj, hyj⟩ ↦ by
        rw [← hyj, LinearMap.mem_ker, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne (β := fun k ↦ K.X k) j i yj hj.symm
    ext j; by_cases hji : j = i
    · subst hji; simpa [LinearMap.mem_ker] using hle hx
    · rw [DirectSum.lof_eq_of]; exact DirectSum.of_eq_of_ne (β := fun k ↦ K.X k) i j xi hji
/-- An element in the `n`-th summand lies in degree `n` of `cochainTotalGrading K`. -/
@[simp] theorem of_mem_cochainTotalGrading (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.X n) : of (fun k : ℤ ↦ K.X k) n x ∈ (cochainTotalGrading K).piece n := ⟨x, rfl⟩
/-- The total differential on `⨁ n : ℤ, K.X n`, mapping degree `n` to `n + 1` via `K.d`. -/
noncomputable def cochainTotalDiff (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    Module.End R (⨁ n : ℤ, K.X n) := DirectSum.toModule R ℤ (⨁ n : ℤ, K.X n) fun n ↦
  (DirectSum.lof R ℤ (fun k ↦ K.X k) (n + 1)).comp (K.d n (n + 1)).hom
/-- Evaluation of `cochainTotalDiff K` on a summand. -/
@[simp] theorem cochainTotalDiff_of (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (x : K.X n) :
    cochainTotalDiff K (of (fun k : ℤ ↦ K.X k) n x) =
      of (fun k : ℤ ↦ K.X k) (n + 1) ((K.d n (n + 1)).hom x) := by
  rw [← DirectSum.lof_eq_of R, cochainTotalDiff, DirectSum.toModule_lof]; rfl
/-- `cochainTotalDiff K` is homogeneous of degree `+1`. -/
theorem isHomogeneous_cochainTotalDiff (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsHomogeneous (cochainTotalDiff K) (cochainTotalGrading K).piece (cochainTotalGrading K).piece
      1 := TauCeti.LinearMap.isHomogeneous_def.mpr fun n _ ⟨_, hx⟩ ↦ by
  rw [← hx, DirectSum.lof_eq_of, cochainTotalDiff_of]; exact of_mem_cochainTotalGrading K _ _
/-- `cochainTotalDiff K` squares to zero. -/
theorem cochainTotalDiff_comp_self (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    cochainTotalDiff K ∘ₗ cochainTotalDiff K = 0 := ds_ext fun n x ↦ by
  have h0 := congr_arg (fun f : K.X n ⟶ K.X (n + 1 + 1) ↦ f.hom x) (K.d_comp_d n (n + 1) _)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply] at h0
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cochainTotalDiff_of, h0, map_zero]
/-- Lift a cochain complex morphism `f : K ⟶ L` to a degree-`0` linear map on total direct sums. -/
noncomputable def cochainMapToLinear (f : K ⟶ L) : (⨁ n : ℤ, K.X n) →ₗ[R] (⨁ n : ℤ, L.X n) :=
  DirectSum.toModule R ℤ (⨁ n : ℤ, L.X n) fun n ↦
    (DirectSum.lof R ℤ (fun k ↦ L.X k) n).comp (f.f n).hom
@[simp] private theorem cochainMapToLinear_of (f : K ⟶ L) (n : ℤ) (x : K.X n) :
    cochainMapToLinear f (of (fun k : ℤ ↦ K.X k) n x) = of (fun k : ℤ ↦ L.X k) n ((f.f n).hom x) :=
  by rw [← DirectSum.lof_eq_of R, cochainMapToLinear, DirectSum.toModule_lof]; rfl
private theorem cochainMapToLinear_comp (f : K ⟶ L) (g : L ⟶ M) :
    cochainMapToLinear (f ≫ g) = cochainMapToLinear g ∘ₗ cochainMapToLinear f :=
  ds_ext fun _ _ ↦ by simp
private theorem cochainMapToLinear_comm_diff (f : K ⟶ L) :
    cochainTotalDiff L ∘ₗ cochainMapToLinear f = cochainMapToLinear f ∘ₗ cochainTotalDiff K :=
  ds_ext fun n x ↦ by
    have hc := congr_arg (fun g : K.X n ⟶ L.X (n + 1) ↦ g.hom x) (f.comm n (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    simp only [LinearMap.comp_apply, cochainMapToLinear_of, cochainTotalDiff_of, hc]
private noncomputable def cochainNegOneToLinear (h : Cochain K K (-1)) :
    Module.End R (⨁ n : ℤ, K.X n) := DirectSum.toModule R ℤ (⨁ n : ℤ, K.X n) fun n ↦
  (DirectSum.lof R ℤ (fun k ↦ K.X k) (n + (-1))).comp (h.v n (n + (-1)) rfl).hom
@[simp] private theorem cochainNegOneToLinear_of (h : Cochain K K (-1)) (n : ℤ) (x : K.X n) :
    cochainNegOneToLinear h (of (fun k : ℤ ↦ K.X k) n x) =
      of (fun k : ℤ ↦ K.X k) (n + (-1)) ((h.v n (n + (-1)) rfl).hom x) := by
  rw [← DirectSum.lof_eq_of R, cochainNegOneToLinear, DirectSum.toModule_lof]; rfl
/-- Lift a categorical `SpecialContraction K L` to a `LinearSpecialContraction`. -/
noncomputable def cochainSpecialContractionToLinear (s : SpecialContraction K L) :
    LinearSpecialContraction (cochainTotalDiff K) (cochainTotalDiff L) where
  incl := cochainMapToLinear s.incl
  proj := cochainMapToLinear s.proj
  homotopy := cochainNegOneToLinear s.homotopy
  dM_comp_incl := cochainMapToLinear_comm_diff s.incl
  proj_comp_dM := (cochainMapToLinear_comm_diff s.proj).symm
  proj_comp_incl := by
    rw [← cochainMapToLinear_comp, s.incl_comp_proj]; exact ds_ext fun _ _ ↦ by simp
  dM_comp_homotopy_add_homotopy_comp_dM := ds_ext fun n x ↦ by
    have hv := congr_arg (fun c : Cochain K K 0 ↦ (c.v n n (add_zero n)).hom x) s.δ_homotopy
    rw [δ_v (-1) 0 (by omega) s.homotopy n n (add_zero n) (n + (-1)) (n + 1) rfl rfl] at hv
    simp only [Int.negOnePow_zero, one_smul, Cochain.ofHom_v, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.comp_f, ModuleCat.hom_add, ModuleCat.hom_sub,
      ModuleCat.hom_id, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply] at hv
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      cochainTotalDiff_of, cochainNegOneToLinear_of, cochainMapToLinear_of]
    rw [of_hom_d (by omega : (n + (-1)) + 1 = n),
      of_hom_cochain_v s.homotopy (by omega : (n + 1) + (-1) = n) rfl (by omega), ← map_add,
      ← map_sub]; exact congr_arg (of (fun k : ℤ ↦ K.X k) n) (by simpa only [add_comm] using hv)
  homotopy_comp_incl := ds_ext fun n x ↦ by
    have hv := congr_arg (fun c : Cochain L K (-1) ↦ (c.v n _ rfl).hom x) s.incl_comp_homotopy
    rw [Cochain.comp_v _ _ (zero_add (-1)) n n (n + (-1)) (add_zero n) rfl] at hv
    simp only [Cochain.ofHom_v, Cochain.zero_v, ModuleCat.hom_comp, ModuleCat.hom_zero,
      LinearMap.comp_apply, LinearMap.zero_apply] at hv; simp [hv]
  proj_comp_homotopy := ds_ext fun n x ↦ by
    have hv := congr_arg (fun c : Cochain K L (-1) ↦ (c.v n _ rfl).hom x) s.homotopy_comp_proj
    rw [Cochain.comp_v _ _ (add_zero (-1)) n (n + (-1)) (n + (-1)) rfl (add_zero _)] at hv
    simp only [Cochain.ofHom_v, Cochain.zero_v, ModuleCat.hom_comp, ModuleCat.hom_zero,
      LinearMap.comp_apply, LinearMap.zero_apply] at hv; simp [hv]
  homotopy_comp_homotopy := ds_ext fun n x ↦ by
    have hv := congr_arg (fun c : Cochain K K (-2) ↦ (c.v n _ rfl).hom x) s.homotopy_comp_homotopy
    rw [Cochain.comp_v _ _ (by omega : (-1 : ℤ) + (-1) = -2) n (n + (-1)) (n + (-2)) rfl
      (by omega)] at hv
    simp only [Cochain.zero_v, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] at hv
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, cochainNegOneToLinear_of]
    rw [of_hom_cochain_v s.homotopy (by omega : (n + (-1)) + (-1) = n + (-2)) rfl (by omega), hv,
      map_zero]
/-- Homogeneity (degree `0`) of `(cochainSpecialContractionToLinear s).incl`. -/
theorem isHomogeneous_cochainSpecialContraction_incl (s : SpecialContraction K L) :
    IsHomogeneous (cochainSpecialContractionToLinear s).incl (cochainTotalGrading L).piece
      (cochainTotalGrading K).piece 0 := TauCeti.LinearMap.isHomogeneous_def.mpr fun n _ ⟨_, hx⟩ ↦
  by rw [← hx, DirectSum.lof_eq_of, cochainSpecialContractionToLinear, cochainMapToLinear_of,
    add_zero]; exact of_mem_cochainTotalGrading K n _
/-- Homogeneity (degree `0`) of `(cochainSpecialContractionToLinear s).proj`. -/
theorem isHomogeneous_cochainSpecialContraction_proj (s : SpecialContraction K L) :
    IsHomogeneous (cochainSpecialContractionToLinear s).proj (cochainTotalGrading K).piece
      (cochainTotalGrading L).piece 0 := TauCeti.LinearMap.isHomogeneous_def.mpr fun n _ ⟨_, hx⟩ ↦
  by rw [← hx, DirectSum.lof_eq_of, cochainSpecialContractionToLinear, cochainMapToLinear_of,
    add_zero]; exact of_mem_cochainTotalGrading L n _
/-- Homogeneity (degree `-1`) of `(cochainSpecialContractionToLinear s).homotopy`. -/
theorem isHomogeneous_cochainSpecialContraction_homotopy (s : SpecialContraction K L) :
    IsHomogeneous (cochainSpecialContractionToLinear s).homotopy (cochainTotalGrading K).piece
      (cochainTotalGrading K).piece (-1) :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ ⟨_, hx⟩ ↦ by
    rw [← hx, DirectSum.lof_eq_of, cochainSpecialContractionToLinear, cochainNegOneToLinear_of]
    exact of_mem_cochainTotalGrading K _ _
/-- Lifting `SpecialContraction.refl K` agrees with `LinearSpecialContraction.refl`. -/
@[simp] theorem cochainSpecialContractionToLinear_refl (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    cochainSpecialContractionToLinear (SpecialContraction.refl K) =
      LinearSpecialContraction.refl (cochainTotalDiff K) :=
  LinearSpecialContraction.ext (ds_ext fun _ _ ↦ by simp [cochainSpecialContractionToLinear])
    (ds_ext fun _ _ ↦ by simp [cochainSpecialContractionToLinear])
    (ds_ext fun _ _ ↦ by simp [cochainSpecialContractionToLinear])
/-- Compatibility of `cochainSpecialContractionToLinear` with `SpecialContraction.trans`. -/
theorem cochainSpecialContractionToLinear_trans (s₁ : SpecialContraction K L)
    (s₂ : SpecialContraction L M) :
    (cochainSpecialContractionToLinear (s₁.trans s₂)).incl =
      (cochainSpecialContractionToLinear s₁).incl ∘ₗ (cochainSpecialContractionToLinear s₂).incl ∧
    (cochainSpecialContractionToLinear (s₁.trans s₂)).proj =
      (cochainSpecialContractionToLinear s₂).proj ∘ₗ (cochainSpecialContractionToLinear s₁).proj ∧
    (cochainSpecialContractionToLinear (s₁.trans s₂)).homotopy =
      (cochainSpecialContractionToLinear s₁).homotopy +
        (cochainSpecialContractionToLinear s₁).incl ∘ₗ
          (cochainSpecialContractionToLinear s₂).homotopy ∘ₗ
            (cochainSpecialContractionToLinear s₁).proj := by
  refine ⟨by simp [cochainSpecialContractionToLinear, cochainMapToLinear_comp],
    by simp [cochainSpecialContractionToLinear, cochainMapToLinear_comp], ds_ext fun n x ↦ ?_⟩
  simp only [cochainSpecialContractionToLinear, SpecialContraction.trans_homotopy,
    LinearMap.add_apply, LinearMap.comp_apply, cochainNegOneToLinear_of, cochainMapToLinear_of,
    Cochain.add_v, ModuleCat.hom_add, map_add]; congr 1
  rw [Cochain.comp_v _ _ (zero_add (-1)) n n (n + (-1)) (add_zero n) rfl,
    Cochain.comp_v _ _ (add_zero (-1)) n (n + (-1)) (n + (-1)) rfl (add_zero _)]
  simp [Cochain.ofHom_v]
/-- Compatibility of `cochainSpecialContractionToLinear` with `SpecialContraction.ofIso`. -/
theorem cochainSpecialContractionToLinear_ofIso (e : K ≅ L) :
    (cochainSpecialContractionToLinear (SpecialContraction.ofIso e)).incl =
      cochainMapToLinear e.inv ∧
    (cochainSpecialContractionToLinear (SpecialContraction.ofIso e)).proj =
      cochainMapToLinear e.hom ∧
    (cochainSpecialContractionToLinear (SpecialContraction.ofIso e)).homotopy = 0 :=
  ⟨by simp [cochainSpecialContractionToLinear], by simp [cochainSpecialContractionToLinear],
   ds_ext fun _ _ ↦ by simp [cochainSpecialContractionToLinear]⟩
end CochainContractionBridge
/-! ### Section 2: Low-Arity Kadeishvili–Merkulov Transfer & Stasheff Coherence -/
section HomotopyTransfer
variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup H] [Module R H]
section WeakTransfer
variable (𝒜 : AInfinityAlgebra R A) {GH : InternalGrading R H ℤ} {dH : Module.End R H}
  (c : LinearContraction 𝒜.differential dH)
  (hh : IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
  (hincl : IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
  (hproj : IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0)
/-- Homotopy transfer along a general `LinearContraction` via GLS normalization. -/
noncomputable def weakTransfer : AInfinityAlgebra R H :=
  𝒜.transfer (c.normalize 𝒜.differential_comp_self_eq_zero)
    (c.isHomogeneous_normalize_homotopy 𝒜.differential_comp_self_eq_zero
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ 𝒜.differential_mem_piece hx)
      hincl hproj hh) (by simpa only [LinearContraction.normalize_incl] using hincl)
    (by simpa only [LinearContraction.normalize_proj] using hproj)
/-- The internal grading of `weakTransfer` is `GH`. -/
@[simp] theorem weakTransfer_grading : (weakTransfer 𝒜 c hh hincl hproj).grading = GH :=
  𝒜.transfer_grading _ _ _ _
/-- The unary operation `m 1` of `weakTransfer` agrees with `dH`. -/
@[simp] theorem weakTransfer_m_one (x : H) : (weakTransfer 𝒜 c hh hincl hproj).m 1 ![x] = dH x := by
  rw [← AInfinityAlgebra.differential_apply, weakTransfer, AInfinityAlgebra.differential_transfer]
/-- The binary operation `m 2` of `weakTransfer` is `p ∘ m₂ ∘ (i × i)`. -/
@[simp] theorem weakTransfer_m_two (a b : H) :
    (weakTransfer 𝒜 c hh hincl hproj).m 2 ![a, b] = c.proj (𝒜.mul (c.incl a) (c.incl b)) := by
  simp [weakTransfer]
/-- Explicit Merkulov tree formula for `m 3` of `weakTransfer` with GLS-normalized homotopy. -/
theorem weakTransfer_m_three (x y z : H) : (weakTransfer 𝒜 c hh hincl hproj).m 3 ![x, y, z] =
    c.proj (𝒜.m 3 ![c.incl x, c.incl y, c.incl z]) +
      c.proj (𝒜.m 2 ![(c.normalize 𝒜.differential_comp_self_eq_zero).homotopy
        (𝒜.m 2 ![c.incl x, c.incl y]), c.incl z]) -
      c.proj (𝒜.m 2 ![c.incl (GH.koszulTwist 1 x),
        (c.normalize 𝒜.differential_comp_self_eq_zero).homotopy
          (𝒜.m 2 ![c.incl y, c.incl z])]) := by
  simp [weakTransfer, AInfinityAlgebra.m_three_transfer]
end WeakTransfer
/-- For a strict DGA, the transferred `m 3` simplifies to the pure 2-tree Merkulov formula. -/
theorem dga_transferredM3_eq {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] {d : B →ₗ[R] B} (h : IsDGAlgebra ℬ d) {GH : InternalGrading R H ℤ}
    {dH : Module.End R H}
    (c : LinearSpecialContraction (dga_to_strictAInfinityAlgebra h).differential dH)
    (hh : IsHomogeneous c.homotopy (dga_to_strictAInfinityAlgebra h).grading.piece
      (dga_to_strictAInfinityAlgebra h).grading.piece (-1))
    (hincl : IsHomogeneous c.incl GH.piece (dga_to_strictAInfinityAlgebra h).grading.piece 0)
    (hproj : IsHomogeneous c.proj (dga_to_strictAInfinityAlgebra h).grading.piece GH.piece 0)
    (a b c' : H) : ((dga_to_strictAInfinityAlgebra h).transfer c hh hincl hproj).m 3 ![a, b, c'] =
      c.proj (c.homotopy (c.incl a * c.incl b) * c.incl c') -
        c.proj (c.incl (GH.koszulTwist 1 a) * c.homotopy (c.incl b * c.incl c')) := by
  rw [AInfinityAlgebra.m_three_transfer]; simp
section StasheffCoherence
variable (𝒜 : AInfinityAlgebra R A) {GH : InternalGrading R H ℤ} {dH : Module.End R H}
  (c : LinearSpecialContraction 𝒜.differential dH)
  (hh : IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
  (hincl : IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
  (hproj : IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0)
private theorem transfer_m_one {𝒜 : AInfinityAlgebra R A} {GH : InternalGrading R H ℤ}
    {dH : Module.End R H} {c : LinearSpecialContraction 𝒜.differential dH}
    {hh : IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1)}
    {hincl : IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0}
    {hproj : IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0} (x : H) :
    (𝒜.transfer c hh hincl hproj).m 1 ![x] = dH x := by
  rw [← AInfinityAlgebra.differential_apply, AInfinityAlgebra.differential_transfer]
/-- General (non-homogeneous) associativity-up-to-`m₃` homotopy identity for transferred `m₂`. -/
theorem transferredM2_associative_upTo_m3_general (a b c' : H) :
    let 𝒯 := 𝒜.transfer c hh hincl hproj
    𝒯.m 2 ![𝒯.m 2 ![a, b], c'] - 𝒯.m 2 ![a, 𝒯.m 2 ![b, c']] =
      -(dH (𝒯.m 3 ![a, b, c']) + 𝒯.m 3 ![dH a, b, c'] + 𝒯.m 3 ![GH.koszulTwist 1 a, dH b, c'] +
        𝒯.m 3 ![GH.koszulTwist 1 a, GH.koszulTwist 1 b, dH c']) := by
  intro 𝒯; have h3 := 𝒯.m_one_m_three a b c'
  rw [𝒜.transfer_grading] at h3; simp only [𝒯, transfer_m_one] at h3; rw [h3]; abel
/-- Associativity of transferred `m 2` up to `m 3` homotopy for homogeneous elements. -/
theorem transferredM2_associative_upTo_m3 {p q : ℤ} {a b : H}
    (ha : a ∈ GH.piece p) (hb : b ∈ GH.piece q) (c' : H) : let 𝒯 := 𝒜.transfer c hh hincl hproj
    𝒯.m 2 ![𝒯.m 2 ![a, b], c'] - 𝒯.m 2 ![a, 𝒯.m 2 ![b, c']] =
      -(dH (𝒯.m 3 ![a, b, c']) + 𝒯.m 3 ![dH a, b, c'] + negOnePowCast R p • 𝒯.m 3 ![a, dH b, c'] +
        negOnePowCast R (p + q) • 𝒯.m 3 ![a, b, dH c']) := by
  intro 𝒯; have h3 := 𝒯.stasheff_arity_three a b c' p q (by rwa [𝒜.transfer_grading])
    (by rwa [𝒜.transfer_grading])
  simp only [𝒯, transfer_m_one] at h3; rw [← zero_sub, ← h3]; abel
/-- On `dH`-cycles, the associator of transferred `m 2` is `- dH (m 3 (a, b, c'))`. -/
theorem transferredM2_associator_boundary_of_cycles {a b c' : H}
    (ha : dH a = 0) (hb : dH b = 0) (hc' : dH c' = 0) : let 𝒯 := 𝒜.transfer c hh hincl hproj
    𝒯.m 2 ![𝒯.m 2 ![a, b], c'] - 𝒯.m 2 ![a, 𝒯.m 2 ![b, c']] = -dH (𝒯.m 3 ![a, b, c']) := by
  intro 𝒯; rw [transferredM2_associative_upTo_m3_general 𝒜 c hh hincl hproj a b c', ha, hb, hc',
    𝒯.m_three_zero_first, 𝒯.m_three_zero_second, 𝒯.m_three_zero_third, add_zero, add_zero, add_zero]
end StasheffCoherence
/-- In a minimal transfer (`dH = 0`), Stasheff's arity-4 identity is the 5-term pentagon. -/
theorem transferred_minimal_stasheff_pentagon (𝒜 : AInfinityAlgebra R A)
    {GH : InternalGrading R H ℤ}
    (c : LinearSpecialContraction 𝒜.differential (0 : Module.End R H))
    (hh : IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
    (hincl : IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
    (hproj : IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0)
    {p q r : ℤ} {a b c' : H} (ha : a ∈ GH.piece p) (hb : b ∈ GH.piece q)
    (hc' : c' ∈ GH.piece r) (d : H) : let 𝒯 := 𝒜.transfer c hh hincl hproj
    𝒯.m 2 ![𝒯.m 3 ![a, b, c'], d] + negOnePowCast R p • 𝒯.m 2 ![a, 𝒯.m 3 ![b, c', d]] =
      𝒯.m 3 ![𝒯.m 2 ![a, b], c', d] - 𝒯.m 3 ![a, 𝒯.m 2 ![b, c'], d] +
        𝒯.m 3 ![a, b, 𝒯.m 2 ![c', d]] := by
  intro 𝒯; have h4 := 𝒯.stasheff_arity_four a b c' d p q r (by rwa [𝒜.transfer_grading])
    (by rwa [𝒜.transfer_grading]) (by rwa [𝒜.transfer_grading])
  simp only [𝒯, transfer_m_one, LinearMap.zero_apply] at h4
  rw [(𝒯.m 4).map_coord_zero (0 : Fin 4) (by simp), (𝒯.m 4).map_coord_zero (1 : Fin 4) (by simp),
    (𝒯.m 4).map_coord_zero (2 : Fin 4) (by simp), (𝒯.m 4).map_coord_zero (3 : Fin 4) (by simp),
    smul_zero, smul_zero, smul_zero, zero_sub, sub_zero, sub_zero, sub_zero, sub_zero] at h4
  rw [← add_zero (_ + _), ← h4]; abel
end HomotopyTransfer
/-! ### Section 3: Triple Massey Products via Transferred `m₃` -/
section TripleMasseyTransfer
variable {R A : Type*} [CommRing R]
section DGACohomologyEquiv
variable [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
private noncomputable def liftCohomology {M : Type*} [AddCommGroup M] [Module R M]
    (h : IsDGAlgebra 𝒜 d) (f : h.cycles →ₗ[R] M) (hf : ∀ x ∈ h.boundaries, f x = 0) :
    h.Cohomology →ₗ[R] M where
  toFun x := Quotient.liftOn' x f fun _ _ hab ↦ sub_eq_zero.mp <| by
    rw [← map_sub]; exact hf _ (h.quotientMk_eq_zero_iff.mp
      (by rw [map_sub, sub_eq_zero]; exact Quotient.sound' hab))
  map_add' x y := by
    obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y; exact map_add f _ _
  map_smul' r x := by obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x; exact map_smul f r _
private theorem dga_cycles_iff_aInfinity_cycles (h : IsDGAlgebra 𝒜 d) (x : A) :
    x ∈ h.cycles ↔ x ∈ (dga_to_strictAInfinityAlgebra h).cycles := by
  rw [h.mem_cycles, AInfinityAlgebra.mem_cycles, dga_to_strictAInfinityAlgebra_m_one]; rfl
private theorem dga_boundaries_iff_aInfinity_boundaries (h : IsDGAlgebra 𝒜 d) (x : A) :
    x ∈ LinearMap.range d ↔ x ∈ (dga_to_strictAInfinityAlgebra h).boundaries := by
  simp [AInfinityAlgebra.mem_boundaries, dga_to_strictAInfinityAlgebra_m_one]
/-- Canonical `R`-linear equivalence from DGA cohomology to `A_∞` cohomology. -/
noncomputable def dgaCohomologyEquivAInfinity (h : IsDGAlgebra 𝒜 d) :
    h.Cohomology ≃ₗ[R] (dga_to_strictAInfinityAlgebra h).Cohomology :=
  let Ainf := dga_to_strictAInfinityAlgebra h
  let mkQ := Ideal.Quotient.mkₐ R h.boundaries.asIdeal
  let toFun : h.Cohomology →ₗ[R] Ainf.Cohomology := liftCohomology h
    { toFun := fun z ↦ Ainf.cohomologyClass ((dga_cycles_iff_aInfinity_cycles h z.1).mp z.2)
      map_add' := fun _ _ ↦ Ainf.cohomologyClass_add _ _
      map_smul' := fun r _ ↦ Ainf.cohomologyClass_smul r _ }
    (fun z hz ↦ (Ainf.cohomologyClass_eq_zero_iff _).mpr
      ((dga_boundaries_iff_aInfinity_boundaries h z.1).mp (h.mem_boundaries.mp hz)))
  let invFun : Ainf.Cohomology →ₗ[R] h.Cohomology := Submodule.liftQ Ainf.boundariesInCycles
    { toFun := fun z ↦ mkQ ⟨z.1, (dga_cycles_iff_aInfinity_cycles h z.1).mpr z.2⟩
      map_add' := fun x y ↦ map_add mkQ ⟨x.1, (dga_cycles_iff_aInfinity_cycles h x.1).mpr x.2⟩
        ⟨y.1, (dga_cycles_iff_aInfinity_cycles h y.1).mpr y.2⟩
      map_smul' := fun r x ↦ map_smul mkQ r ⟨x.1, (dga_cycles_iff_aInfinity_cycles h x.1).mpr x.2⟩ }
    (fun z hz ↦ h.quotientMk_eq_zero_iff.mpr (h.mem_boundaries.mpr
      ((dga_boundaries_iff_aInfinity_boundaries h z.1).mpr (Ainf.mem_boundariesInCycles.mp hz))))
  LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun c ↦ by
      obtain ⟨_, hx, rfl⟩ := Ainf.exists_cohomologyClass_eq c
      rw [LinearMap.comp_apply, LinearMap.id_apply, AInfinityAlgebra.cohomologyClass_eq_mk]
      exact Ainf.cohomologyClass_eq_mk hx)
    (LinearMap.ext fun c ↦ by
      obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective c
      change invFun (Ainf.cohomologyClass _) = _; rw [AInfinityAlgebra.cohomologyClass_eq_mk]; rfl)
/-- Action of `dgaCohomologyEquivAInfinity h` on a DGA cohomology class. -/
@[simp] theorem dgaCohomologyEquivAInfinity_mk (h : IsDGAlgebra 𝒜 d) (z : h.cycles) :
    dgaCohomologyEquivAInfinity h (Ideal.Quotient.mk h.boundaries.asIdeal z) =
      (dga_to_strictAInfinityAlgebra h).cohomologyClass
        (show (z : A) ∈ (dga_to_strictAInfinityAlgebra h).cycles by
          rw [(dga_to_strictAInfinityAlgebra h).mem_cycles, dga_to_strictAInfinityAlgebra_m_one]
          exact h.mem_cycles.mp z.2) := by rfl
/-- Inverse action of `dgaCohomologyEquivAInfinity h` on an `A_∞`-cohomology class. -/
@[simp] theorem dgaCohomologyEquivAInfinity_symm_cohomologyClass (h : IsDGAlgebra 𝒜 d)
    {x : A} (hx : x ∈ (dga_to_strictAInfinityAlgebra h).cycles) :
    (dgaCohomologyEquivAInfinity h).symm ((dga_to_strictAInfinityAlgebra h).cohomologyClass hx) =
      Ideal.Quotient.mk h.boundaries.asIdeal ⟨x, h.mem_cycles.mpr (by simpa only
        [AInfinityAlgebra.mem_cycles, dga_to_strictAInfinityAlgebra_m_one,
          Matrix.cons_val_zero] using hx)⟩ :=
  (dgaCohomologyEquivAInfinity h).injective
    (by rw [LinearEquiv.apply_symm_apply, dgaCohomologyEquivAInfinity_mk])
/-- `dgaCohomologyEquivAInfinity h` preserves cohomology multiplication. -/
@[simp] theorem dgaCohomologyEquivAInfinity_mul (h : IsDGAlgebra 𝒜 d) (x y : h.Cohomology) :
    dgaCohomologyEquivAInfinity h (x * y) =
      dgaCohomologyEquivAInfinity h x * dgaCohomologyEquivAInfinity h y := by
  obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, dgaCohomologyEquivAInfinity_mk, dgaCohomologyEquivAInfinity_mk,
    dgaCohomologyEquivAInfinity_mk, AInfinityAlgebra.cohomology_mul_eq_cohomologyMul,
    AInfinityAlgebra.cohomologyMul_cohomologyClass]
  exact AInfinityAlgebra.cohomologyClass_congr _ _ _ (by simp)
/-- `dgaCohomologyEquivAInfinity h` preserves homogeneous degrees. -/
theorem dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff (h : IsDGAlgebra 𝒜 d)
    {p : ℤ} (x : h.Cohomology) :
    dgaCohomologyEquivAInfinity h x ∈ (dga_to_strictAInfinityAlgebra h).cohomologyGrading.piece p ↔
      x ∈ h.cohomologyGrading p := by
  rw [AInfinityAlgebra.mem_cohomologyGrading_piece_iff, h.mem_cohomologyGrading]
  refine ⟨fun ⟨a, ha, hap, hcl⟩ ↦ ?_, fun ⟨z, hzp, hz⟩ ↦ ?_⟩
  · rw [dga_to_strictAInfinityAlgebra_grading, InternalGrading.ofDecomposition_piece] at hap
    exact ⟨⟨a, (dga_cycles_iff_aInfinity_cycles h a).mpr ha⟩, hap,
      (dgaCohomologyEquivAInfinity h).injective (by rw [dgaCohomologyEquivAInfinity_mk, hcl])⟩
  · subst hz; exact ⟨z.1, (dga_cycles_iff_aInfinity_cycles h z.1).mp z.2,
      by rwa [dga_to_strictAInfinityAlgebra_grading, InternalGrading.ofDecomposition_piece],
      (dgaCohomologyEquivAInfinity_mk h z).symm⟩
end DGACohomologyEquiv
/-- Transferred `m 3` of a minimal special contraction lands in `𝒜.tripleMasseyProduct`. -/
theorem minimalTransfer_m_three_mem_tripleMasseyProduct {H : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup H] [Module R H] (𝒜 : AInfinityAlgebra R A) {GH : InternalGrading R H ℤ}
    (c : LinearSpecialContraction 𝒜.differential (0 : Module.End R H))
    (hh : IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
    (hincl : IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
    (hproj : IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0) (x y z : H)
    (hxy : 𝒜.cohomologyClass (show c.incl x ∈ 𝒜.cycles by
        rw [𝒜.mem_cycles, ← AInfinityAlgebra.differential_apply, c.dM_incl_apply]; simp) *
      𝒜.cohomologyClass (show c.incl y ∈ 𝒜.cycles by
        rw [𝒜.mem_cycles, ← AInfinityAlgebra.differential_apply, c.dM_incl_apply]; simp) = 0)
    (hyz : 𝒜.cohomologyClass (show c.incl y ∈ 𝒜.cycles by
        rw [𝒜.mem_cycles, ← AInfinityAlgebra.differential_apply, c.dM_incl_apply]; simp) *
      𝒜.cohomologyClass (show c.incl z ∈ 𝒜.cycles by
        rw [𝒜.mem_cycles, ← AInfinityAlgebra.differential_apply, c.dM_incl_apply]; simp) = 0) :
    have hincl_cyc : ∀ w : H, c.incl w ∈ 𝒜.cycles := fun w ↦ by
      rw [𝒜.mem_cycles, ← AInfinityAlgebra.differential_apply, c.dM_incl_apply]; simp
    𝒜.cohomologyClass (hincl_cyc ((𝒜.transfer c hh hincl hproj).m 3 ![x, y, z])) ∈
      𝒜.tripleMasseyProduct (𝒜.cohomologyClass (hincl_cyc x))
        (𝒜.cohomologyClass (hincl_cyc y)) (𝒜.cohomologyClass (hincl_cyc z)) := by
  intro hc
  have hdh : ∀ w ∈ 𝒜.boundaries, 𝒜.m 1 ![c.homotopy w] = w := fun w hw ↦ by
    obtain ⟨v, rfl⟩ := 𝒜.mem_boundaries.mp hw; have hhp := c.incl_proj_apply (𝒜.m 1 ![v])
    rw [show c.proj (𝒜.m 1 ![v]) = 0 by
        rw [← AInfinityAlgebra.differential_apply, c.proj_dM_apply]; rfl,
      map_zero, show 𝒜.differential (𝒜.m 1 ![v]) = 0 by
        rw [AInfinityAlgebra.differential_apply]; exact 𝒜.stasheff_arity_one v,
      map_zero, sub_zero] at hhp
    rw [← AInfinityAlgebra.differential_apply]; exact (sub_eq_zero.mp hhp.symm).symm
  have hbdy : ∀ {u v : H}, 𝒜.cohomologyClass (hc u) * 𝒜.cohomologyClass (hc v) = 0 →
      𝒜.m 2 ![c.incl u, c.incl v] ∈ 𝒜.boundaries := fun h0 ↦ by
    rw [← 𝒜.cohomologyClass_eq_zero_iff (𝒜.m_two_mem_cycles (hc _) (hc _)),
      ← 𝒜.cohomologyMul_cohomologyClass, ← 𝒜.cohomology_mul_eq_cohomologyMul]; exact h0
  let S : 𝒜.TripleMasseyDefiningSystem (𝒜.cohomologyClass (hc x))
      (𝒜.cohomologyClass (hc y)) (𝒜.cohomologyClass (hc z)) :=
    ⟨c.incl x, c.incl y, c.incl z, c.homotopy (𝒜.m 2 ![c.incl x, c.incl y]),
      c.homotopy (𝒜.m 2 ![c.incl y, c.incl z]), hc x, hc y, hc z, rfl, rfl, rfl,
      hdh _ (hbdy hxy), hdh _ (hbdy hyz)⟩
  rw [𝒜.mem_tripleMasseyProduct]; refine ⟨S, ?_⟩
  rw [TripleMasseyDefiningSystem.value_def, 𝒜.cohomologyClass_eq_iff]
  have hproj_S : c.proj S.cycle = (𝒜.transfer c hh hincl hproj).m 3 ![x, y, z] := by
    have ht := hincl.koszulTwist_apply 1 x
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at ht
    rw [TripleMasseyDefiningSystem.cycle_def, AInfinityAlgebra.m_three_transfer, map_add, map_sub]
    dsimp only [S]; rw [ht]; abel
  have hhp := c.incl_proj_apply S.cycle
  rw [show 𝒜.differential S.cycle = 0 by
      rw [AInfinityAlgebra.differential_apply]; exact 𝒜.mem_cycles.mp S.cycle_mem_cycles,
    map_zero, sub_zero] at hhp
  exact 𝒜.mem_boundaries.mpr ⟨c.homotopy S.cycle, by
    rw [← hproj_S, ← AInfinityAlgebra.differential_apply, hhp]; abel⟩
section FieldMassey
variable {K : Type*} [Field K] [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
  [GradedAlgebra 𝒜] {d : A →ₗ[K] A}
private theorem negOnePow_cast_sq (p : ℤ) : ((p.negOnePow : ℤ) : K) * ((p.negOnePow : ℤ) : K) = 1 :=
  by simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using
    congr_arg (fun z : ℤˣ ↦ ((z : ℤ) : K)) (show p.negOnePow * p.negOnePow = 1 by
      rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul])
private theorem dga_tripleMasseySystem_of_aInfinity (h : IsDGAlgebra 𝒜 d)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : h.Cohomology}
    (S : (dga_to_strictAInfinityAlgebra h).TripleMasseyDefiningSystem
      (dgaCohomologyEquivAInfinity h z₁) (dgaCohomologyEquivAInfinity h z₂)
      (dgaCohomologyEquivAInfinity h z₃)) (hS : S.IsHomogeneous p₁ p₂ p₃) :
    h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ S.a S.b S.c
        ((p₁.negOnePow : K) • S.u) ((p₂.negOnePow : K) • S.v) ∧
      h.tripleMasseyCocycle p₁ p₂ S.a S.c ((p₁.negOnePow : K) • S.u)
          ((p₂.negOnePow : K) • S.v) = -(p₂.negOnePow : K) • S.cycle := by
  have hpc : ∀ {p : ℤ} {x : A}, x ∈ (dga_to_strictAInfinityAlgebra h).grading.piece p → x ∈ 𝒜 p :=
    fun hx ↦ by simpa [dga_to_strictAInfinityAlgebra_grading] using hx
  have hcl : ∀ {x : A} (hx : x ∈ (dga_to_strictAInfinityAlgebra h).cycles) {z : h.Cohomology},
      (dga_to_strictAInfinityAlgebra h).cohomologyClass hx = dgaCohomologyEquivAInfinity h z →
      ∃ hx0 : d x = 0, Ideal.Quotient.mk h.boundaries.asIdeal ⟨x, h.mem_cycles.mpr hx0⟩ = z :=
    fun {_} hx {_} hq ↦ ⟨h.mem_cycles.mp ((dga_cycles_iff_aInfinity_cycles h _).mpr hx),
      (dgaCohomologyEquivAInfinity h).injective (by rw [dgaCohomologyEquivAInfinity_mk, hq])⟩
  refine ⟨(h.isTripleMasseySystem_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hpc hS.a_mem, hpc hS.b_mem,
      hpc hS.c_mem, Submodule.smul_mem _ _ (hpc hS.u_mem), Submodule.smul_mem _ _ (hpc hS.v_mem),
      hcl S.a_mem_cycles S.cohomologyClass_a, hcl S.b_mem_cycles S.cohomologyClass_b,
      hcl S.c_mem_cycles S.cohomologyClass_c,
      by simp [show d S.u = S.a * S.b by simpa using S.m_one_u],
      by simp [show d S.v = S.b * S.c by simpa using S.m_one_v]⟩, ?_⟩
  have htw : (dga_to_strictAInfinityAlgebra h).grading.koszulTwist 1 S.a =
      ((p₁.negOnePow : ℤ) : K) • S.a := by
    rw [dga_to_strictAInfinityAlgebra_grading]; simpa only [one_mul] using
      InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 (hpc hS.a_mem) 1
  have hs2 : (((p₁ + p₂ - 1).negOnePow : ℤ) : K) * ((p₁.negOnePow : ℤ) : K) =
      -((p₂.negOnePow : ℤ) : K) := by
    simpa only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] using
      congr_arg (fun z : ℤˣ ↦ ((z : ℤ) : K))
        (show (p₁ + p₂ - 1).negOnePow * p₁.negOnePow = -(p₂.negOnePow) by
          rw [← Int.negOnePow_add, show p₁ + p₂ - 1 + p₁ = 2 * p₁ + p₂ - 1 by omega, sub_eq_add_neg,
            Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, Int.negOnePow_neg,
            Int.negOnePow_one, mul_neg_one])
  rw [h.tripleMasseyCocycle_def, TripleMasseyDefiningSystem.cycle_def]
  simp only [dga_to_strictAInfinityAlgebra_m_two, dga_to_strictAInfinityAlgebra_m_of_three_le h
    le_rfl, _root_.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, htw,
    mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, neg_smul]
  rw [mul_comm ((p₁.negOnePow : ℤ) : K) ((p₂.negOnePow : ℤ) : K), hs2, neg_smul, neg_mul,
    neg_smul]; abel
private theorem aInfinity_tripleMasseySystem_of_dga (h : IsDGAlgebra 𝒜 d)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : h.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v) :
    ∃ (S : (dga_to_strictAInfinityAlgebra h).TripleMasseyDefiningSystem
        (dgaCohomologyEquivAInfinity h z₁) (dgaCohomologyEquivAInfinity h z₂)
        (dgaCohomologyEquivAInfinity h z₃)), S.IsHomogeneous p₁ p₂ p₃ ∧
        h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v = -(p₂.negOnePow : K) • S.cycle := by
  rcases (h.isTripleMasseySystem_iff _ _ _ _ _ _ _ _ _ _ _).mp hT with
    ⟨ha₁, ha₂, ha₃, hu, hv, ⟨hda₁, hcl₁⟩, ⟨hda₂, hcl₂⟩, ⟨hda₃, hcl₃⟩, hdu, hdv⟩
  have hdm : ∀ {p : ℤ} {w x y : A}, d w = (p.negOnePow : K) • (x * y) →
      (dga_to_strictAInfinityAlgebra h).m 1 ![(p.negOnePow : K) • w] =
        (dga_to_strictAInfinityAlgebra h).m 2 ![x, y] := fun {p _ _ _} hw ↦ by
    simp only [dga_to_strictAInfinityAlgebra_m_one, dga_to_strictAInfinityAlgebra_m_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, hw, smul_smul,
      negOnePow_cast_sq (K := K) p, one_smul]
  let S : (dga_to_strictAInfinityAlgebra h).TripleMasseyDefiningSystem
      (dgaCohomologyEquivAInfinity h z₁) (dgaCohomologyEquivAInfinity h z₂)
      (dgaCohomologyEquivAInfinity h z₃) :=
    ⟨a₁, a₂, a₃, (p₁.negOnePow : K) • u, (p₂.negOnePow : K) • v,
      (dga_cycles_iff_aInfinity_cycles h a₁).mp (h.mem_cycles.mpr hda₁),
      (dga_cycles_iff_aInfinity_cycles h a₂).mp (h.mem_cycles.mpr hda₂),
      (dga_cycles_iff_aInfinity_cycles h a₃).mp (h.mem_cycles.mpr hda₃),
      by rw [← hcl₁, dgaCohomologyEquivAInfinity_mk],
      by rw [← hcl₂, dgaCohomologyEquivAInfinity_mk],
      by rw [← hcl₃, dgaCohomologyEquivAInfinity_mk], hdm hdu, hdm hdv⟩
  have hS : S.IsHomogeneous p₁ p₂ p₃ :=
    ⟨by simpa [S] using ha₁, by simpa [S] using ha₂, by simpa [S] using ha₃,
      by simpa [S] using Submodule.smul_mem _ _ hu, by simpa [S] using Submodule.smul_mem _ _ hv⟩
  exact ⟨S, hS, by simpa only [S, smul_smul, negOnePow_cast_sq (K := K) p₁,
    negOnePow_cast_sq (K := K) p₂, one_smul] using (dga_tripleMasseySystem_of_aInfinity h S hS).2⟩
private theorem isMasseyDefiningSystem_of_triple (h : IsDGAlgebra 𝒜 d)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : h.Cohomology} {a₁ a₂ a₃ u v : A}
    (hT : h.IsTripleMasseySystem p₁ p₂ p₃ z₁ z₂ z₃ a₁ a₂ a₃ u v) :
    let a : Fin 3 → Fin 3 → A := fun i j ↦ match i.val, j.val with
      | 0, 0 => a₁ | 1, 1 => a₂ | 2, 2 => a₃ | 0, 1 => u | 1, 2 => v | _, _ => 0
    h.IsMasseyDefiningSystem (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] a ∧
      h.masseyCocycle (by omega : 2 ≤ 3) ![p₁, p₂, p₃] a =
        h.tripleMasseyCocycle p₁ p₂ a₁ a₃ u v := by
  intro a; rcases (h.isTripleMasseySystem_iff _ _ _ _ _ _ _ _ _ _ _).mp hT with
    ⟨ha₁, ha₂, ha₃, hu, hv, ⟨hda₁, hcl₁⟩, ⟨hda₂, hcl₂⟩, ⟨hda₃, hcl₃⟩, hdu, hdv⟩
  refine ⟨(h.isMasseyDefiningSystem_iff _ _ _ _).mpr ⟨fun i j hij hnot ↦ ?_, fun i ↦ ?_,
    fun i j hij hnot ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | exact (hnot ⟨rfl, rfl⟩).elim
      | simpa [a, IsDGAlgebra.masseyDegree_self] using ha₁
      | simpa [a, IsDGAlgebra.masseyDegree_self] using ha₂
      | simpa [a, IsDGAlgebra.masseyDegree_self] using ha₃
      | simpa [a, IsDGAlgebra.masseyDegree_three_zero_one] using hu
      | simpa [a, IsDGAlgebra.masseyDegree_three_one_two] using hv
  · fin_cases i <;> first
      | exact ⟨h.mem_cycles.mpr hda₁, hcl₁⟩ | exact ⟨h.mem_cycles.mpr hda₂, hcl₂⟩
      | exact ⟨h.mem_cycles.mpr hda₃, hcl₃⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | exact (hnot ⟨rfl, rfl⟩).elim
      | simpa [a, show Finset.Ico (0 : Fin 3) 1 = {0} by decide,
          IsDGAlgebra.masseyDegree_self] using hdu
      | simpa [a, show Finset.Ico (1 : Fin 3) 2 = {1} by decide,
          IsDGAlgebra.masseyDegree_self] using hdv
  · rw [h.masseyCocycle_def, h.tripleMasseyCocycle_def,
      show Finset.Ico (⟨0, by omega⟩ : Fin 3) ⟨3 - 1, by omega⟩ = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [a, IsDGAlgebra.masseyDegree_self, IsDGAlgebra.masseyDegree_three_zero_one]
/-- **Triple Massey product via transferred `m₃`**: `-(-1)^{p₂} m₃` lies in `h.masseyProduct`. -/
theorem masseyTripleProduct_via_transferredM3 (h : IsDGAlgebra 𝒜 d)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : h.Cohomology}
    (hz₁ : z₁ ∈ h.cohomologyGrading p₁) (hz₂ : z₂ ∈ h.cohomologyGrading p₂)
    (hz₃ : z₃ ∈ h.cohomologyGrading p₃) (h₁₂ : z₁ * z₂ = 0) (h₂₃ : z₂ * z₃ = 0) :
    let Ainf := dga_to_strictAInfinityAlgebra h; let e := dgaCohomologyEquivAInfinity h
    let m₃val := -(p₂.negOnePow : K) • e.symm (Ainf.minimalModel.m 3 ![e z₁, e z₂, e z₃])
    m₃val ∈ h.masseyProduct (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] := by
  intro Ainf e m₃val
  obtain ⟨S, hS, hSval⟩ := Ainf.exists_isHomogeneous_value_eq_minimalModel_m_three
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₁).mpr hz₁)
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₂).mpr hz₂)
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₃).mpr hz₃)
    (by rw [← dgaCohomologyEquivAInfinity_mul, h₁₂, map_zero])
    (by rw [← dgaCohomologyEquivAInfinity_mul, h₂₃, map_zero])
  have hsys := dga_tripleMasseySystem_of_aInfinity h S hS
  have hm := isMasseyDefiningSystem_of_triple h hsys.1
  refine ⟨_, hm.1, e.injective ?_⟩
  rw [dgaCohomologyEquivAInfinity_mk,
    show e m₃val = -(p₂.negOnePow : K) • S.value by simp [m₃val, e, hSval, neg_smul],
    TripleMasseyDefiningSystem.value_def, ← AInfinityAlgebra.cohomologyClass_smul]
  exact AInfinityAlgebra.cohomologyClass_congr _ _ _ (hm.2.trans hsys.2)
/-- Exact indeterminacy criterion for vanishing of the DGA triple Massey product via `m₃`. -/
theorem masseyTripleProduct_indeterminacy_iff_transferredM3 (h : IsDGAlgebra 𝒜 d)
    {p₁ p₂ p₃ : ℤ} {z₁ z₂ z₃ : h.Cohomology}
    (hz₁ : z₁ ∈ h.cohomologyGrading p₁) (hz₂ : z₂ ∈ h.cohomologyGrading p₂)
    (hz₃ : z₃ ∈ h.cohomologyGrading p₃) (h₁₂ : z₁ * z₂ = 0) (h₂₃ : z₂ * z₃ = 0) :
    let Ainf := dga_to_strictAInfinityAlgebra h; let e := dgaCohomologyEquivAInfinity h
    let m₃val := -(p₂.negOnePow : K) • e.symm (Ainf.minimalModel.m 3 ![e z₁, e z₂, e z₃])
    h.IsMasseyTrivial (by omega : 2 ≤ 3) ![p₁, p₂, p₃] ![z₁, z₂, z₃] ↔
      ∃ s ∈ h.cohomologyGrading (p₂ + p₃ - 1),
        ∃ t ∈ h.cohomologyGrading (p₁ + p₂ - 1), z₁ * s + t * z₃ = m₃val := by
  intro Ainf e m₃val
  have hiff := Ainf.exists_isHomogeneous_value_eq_iff_sub_minimalModel_m_three
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₁).mpr hz₁)
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₂).mpr hz₂)
    ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h z₃).mpr hz₃)
    (by rw [← dgaCohomologyEquivAInfinity_mul, h₁₂, map_zero])
    (by rw [← dgaCohomologyEquivAInfinity_mul, h₂₃, map_zero]) (w := 0)
  rw [h.isTripleMasseyTrivial_iff_exists]; constructor
  · rintro ⟨_, _, _, _, _, hT, hcoc_bdy⟩
    obtain ⟨S, hS, hcoc_eq⟩ := aInfinity_tripleMasseySystem_of_dga h hT
    have hSzero : S.value = 0 := by
      rw [TripleMasseyDefiningSystem.value_def, Ainf.cohomologyClass_eq_zero_iff,
        ← dga_boundaries_iff_aInfinity_boundaries h]
      have hmem := Submodule.smul_mem (LinearMap.range d) (-(p₂.negOnePow : K)) (hcoc_eq ▸ hcoc_bdy)
      simpa only [smul_smul, neg_mul_neg, negOnePow_cast_sq (K := K) p₂, one_smul] using hmem
    obtain ⟨s', hs', t', ht', hst'⟩ := hiff.mp ⟨S, hS, hSzero⟩
    have hgr : ∀ {q : ℤ} {w : Ainf.Cohomology}, w ∈ Ainf.cohomologyGrading.piece q →
        (p₂.negOnePow : K) • e.symm w ∈ h.cohomologyGrading q := fun hw ↦ Submodule.smul_mem _ _ <|
      (dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h _).mp (by simpa [e] using hw)
    refine ⟨_, hgr hs', _, hgr ht', e.injective ?_⟩
    simp only [e, m₃val, map_add, dgaCohomologyEquivAInfinity_mul, map_neg, map_smul,
      LinearEquiv.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, hst', zero_sub,
      smul_neg, neg_smul]
  · rintro ⟨s, hs, t, ht, hst⟩
    have hst' : e z₁ * ((p₂.negOnePow : K) • e s) + ((p₂.negOnePow : K) • e t) * e z₃ =
        0 - Ainf.minimalModel.m 3 ![e z₁, e z₂, e z₃] := by
      have h1 := congr_arg (fun w ↦ (p₂.negOnePow : K) • e w) hst; dsimp only [e, m₃val] at h1 ⊢
      rw [map_add, dgaCohomologyEquivAInfinity_mul, dgaCohomologyEquivAInfinity_mul, map_smul,
        LinearEquiv.apply_symm_apply, neg_smul, smul_add, smul_neg, smul_smul,
        negOnePow_cast_sq (K := K) p₂, one_smul, ← mul_smul_comm, ← smul_mul_assoc] at h1
      simpa only [zero_sub] using h1
    obtain ⟨S, hS, hSzero⟩ := hiff.mpr ⟨_, Submodule.smul_mem _ _
      ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h s).mpr hs),
      _, Submodule.smul_mem _ _
      ((dgaCohomologyEquivAInfinity_mem_cohomologyGrading_iff h t).mpr ht), hst'⟩
    have hsys := dga_tripleMasseySystem_of_aInfinity h S hS
    refine ⟨S.a, S.b, S.c, (p₁.negOnePow : K) • S.u, (p₂.negOnePow : K) • S.v, hsys.1,
      hsys.2 ▸ Submodule.smul_mem _ _ ?_⟩
    rw [dga_boundaries_iff_aInfinity_boundaries h, ← Ainf.cohomologyClass_eq_zero_iff
      S.cycle_mem_cycles, ← TripleMasseyDefiningSystem.value_def]; exact hSzero
end FieldMassey
end TripleMasseyTransfer
/-! ### Section 4: BV Laplacian & Induced Gerstenhaber Bracket Structure -/
private theorem isSuperderivation_map_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) : D 1 = 0 := by
  have hmul := hD.leibniz (SetLike.GradedOne.one_mem (A := 𝒜)) 1
  simp only [mul_one, one_mul, koszulSign_zero_right, one_smul] at hmul; exact left_eq_add.mp hmul
private theorem koszulSign_one_sq (p : ZMod 2) :
    ((koszulSign 1 p : ℤˣ) : ℤ) * ((koszulSign 1 p : ℤˣ) : ℤ) = 1 := by fin_cases p <;> decide
private theorem zmod2_eq (p : ZMod 2) : p = 0 ∨ p = 1 := by
  rcases p with ⟨v, hv⟩; match v, hv with | 0, _ => exact .inl rfl | 1, _ => exact .inr rfl
private theorem sum_double_eq_zero_of_anti {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (g : ι → ι → M) (hself : ∀ i, g i i = 0) (hanti : ∀ i j, g i j + g j i = 0) :
    ∑ i : ι, ∑ j : ι, g i j = 0 := by
  classical
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  let s : Finset (ι × ι) := Finset.univ
  rw [(Fintype.sum_prod_type (fun p : ι × ι ↦ g p.1 p.2)).symm,
    (Finset.sum_filter_add_sum_filter_not s (fun p ↦ p.1 = p.2) _).symm,
    Finset.sum_eq_zero (fun p hp ↦ by rw [Finset.mem_filter] at hp; rw [hp.2, hself]), zero_add,
    show s.filter (fun p ↦ p.1 ≠ p.2) = s.filter (fun p ↦ p.1 < p.2) ∪
      s.filter (fun p ↦ p.2 < p.1) by ext p; simp only [s, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, ne_iff_lt_or_gt],
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
    Finset.sum_bij (s := s.filter (fun p ↦ p.2 < p.1)) (t := s.filter (fun p ↦ p.1 < p.2))
      (g := fun p ↦ g p.2 p.1) (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [s] using hp)
      (fun _ _ _ _ h ↦ by ext <;> simp_all)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [s] using hp, rfl⟩) (fun _ _ ↦ rfl),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ ↦ hanti p.1 p.2
private theorem evenOddPair_anti {R α β : Type*} [CommRing R] (i₁ i₂ : α) (j₁ j₂ : β)
    (F : SemiFreeAlgebra R α β) :
    evenPDeriv i₁ (oddPDeriv j₁ (evenPDeriv i₂ (oddPDeriv j₂ F))) +
      evenPDeriv i₂ (oddPDeriv j₂ (evenPDeriv i₁ (oddPDeriv j₁ F))) = 0 := by
  rw [← evenPDeriv_oddPDeriv_comm i₂ j₁, oddPDeriv_comm j₁ j₂, map_neg, map_neg,
    evenPDeriv_comm i₁ i₂, evenPDeriv_oddPDeriv_comm i₁ j₂]; abel
section BVLaplacian
variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
/-- Canonical second-order BV Laplacian `Δ = ∑ ∂_{φ^i} ∂_{φ_i^*} - ∑ ∂_{c_a^*} ∂_{c^a}`. -/
@[expose] noncomputable def bvLaplacian : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ :=
  ∑ i : ι₀, (bvDerivFieldEven i).comp (bvDerivAntifieldEven i) -
    ∑ a : ι₁, (bvDerivAntifieldOdd a).comp (bvDerivFieldOdd a)
/-- Definitional formula for `bvLaplacian`. -/
theorem bvLaplacian_def : bvLaplacian (R := R) (ι₀ := ι₀) (ι₁ := ι₁) =
    ∑ i : ι₀, (bvDerivFieldEven i).comp (bvDerivAntifieldEven i) -
      ∑ a : ι₁, (bvDerivAntifieldOdd a).comp (bvDerivFieldOdd a) := rfl
/-- Pointwise evaluation formula for `bvLaplacian`. -/
theorem bvLaplacian_apply (F : BVAlgebra R ι₀ ι₁) :
    bvLaplacian F = ∑ i : ι₀, bvDerivFieldEven i (bvDerivAntifieldEven i F) -
      ∑ a : ι₁, bvDerivAntifieldOdd a (bvDerivFieldOdd a F) := by
  simp only [bvLaplacian_def, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
/-- `bvLaplacian` is odd (shifts parity by `1` in `ZMod 2`). -/
theorem bvLaplacian_mem {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) :
    bvLaplacian F ∈ bvGrading R ι₀ ι₁ (p + 1) := by
  rw [bvLaplacian_apply]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.sum_mem _ fun a _ ↦ ?_)
  · simpa only [add_zero] using (isSuperderivation_bvDerivFieldEven (R := R) (ι₁ := ι₁) i).map_mem
      ((isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i).map_mem hF)
  · simpa only [add_zero] using
      (isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a).map_mem
        ((isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) a).map_mem hF)
/-- `bvLaplacian` annihilates `1`. -/
@[simp] theorem bvLaplacian_one : bvLaplacian (1 : BVAlgebra R ι₀ ι₁) = 0 := by
  simp [bvLaplacian_apply, isSuperderivation_map_one (isSuperderivation_bvDerivAntifieldEven
    (R := R) _), isSuperderivation_map_one (isSuperderivation_bvDerivFieldOdd (R := R) _)]
/-- `bvLaplacian` squares to zero pointwise. -/
@[simp] theorem bvLaplacian_sq_zero (F : BVAlgebra R ι₀ ι₁) : bvLaplacian (bvLaplacian F) = 0 := by
  let E := fun i : ι₀ ↦ (bvDerivFieldEven (R := R) (ι₁ := ι₁) i).comp (bvDerivAntifieldEven i)
  let O := fun a : ι₁ ↦ (bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) a).comp (bvDerivFieldOdd a)
  have hA := fun i₁ i₂ j₁ j₂ ↦ evenOddPair_anti (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) i₁ i₂ j₁ j₂ F
  have hS : ∀ (i : ι₀ ⊕ ι₁) (j : ι₁ ⊕ ι₀),
      evenPDeriv i (oddPDeriv j (evenPDeriv i (oddPDeriv j F))) = 0 := fun i j ↦ by
    rw [← evenPDeriv_oddPDeriv_comm, oddPDeriv_comp_self, map_zero, map_zero]
  have hOE : ∀ a i, O a (E i F) = -(E i (O a F)) := fun a i ↦
    eq_neg_of_add_eq_zero_left (hA (.inr a) (.inl i) (.inl a) (.inr i))
  rw [show bvLaplacian (bvLaplacian F) = ((∑ i, ∑ j, E i (E j F)) - (∑ i, ∑ a, E i (O a F))) -
        ((∑ a, ∑ i, O a (E i F)) - (∑ a, ∑ b, O a (O b F))) by
      rw [bvLaplacian_apply, bvLaplacian_apply]
      simp only [E, O, LinearMap.comp_apply, map_sub, map_sum, Finset.sum_sub_distrib],
    sum_double_eq_zero_of_anti (fun i j ↦ E i (E j F)) (fun i ↦ hS (.inl i) (.inr i))
      (fun i j ↦ hA (.inl i) (.inl j) (.inr i) (.inr j)),
    sum_double_eq_zero_of_anti (fun a b ↦ O a (O b F)) (fun a ↦ hS (.inr a) (.inl a))
      (fun a b ↦ hA (.inr a) (.inr b) (.inl a) (.inl b)),
    Finset.sum_comm (f := fun a i ↦ O a (E i F))]
  simp_rw [hOE, Finset.sum_neg_distrib]; abel
/-- `bvLaplacian ∘ₗ bvLaplacian = 0`. -/
@[simp] theorem bvLaplacian_comp_self :
    (bvLaplacian (R := R) (ι₀ := ι₀) (ι₁ := ι₁)).comp bvLaplacian = 0 :=
  LinearMap.ext bvLaplacian_sq_zero
/-- Action of `bvLaplacian` on an even field–antifield pair `φ^i φ_i^*`. -/
@[simp] theorem bvLaplacian_evenField_mul_evenAntifield (i : ι₀) :
    bvLaplacian (bvEvenField (R := R) (ι₁ := ι₁) i * bvEvenAntifield i) = 1 := by
  classical
  rw [bvLaplacian_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [(isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) j).leibniz
        (bvEvenField_mem_zero i), bvDerivAntifieldEven_evenField,
        bvDerivAntifieldEven_evenAntifield_of_ne (Ne.symm hji)]; simp) (by simp),
    Finset.sum_eq_zero fun a _ ↦ by
      rw [(isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) a).leibniz
        (bvEvenField_mem_zero i), bvDerivFieldOdd_evenField, bvDerivFieldOdd_evenAntifield]; simp,
    (isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i).leibniz (bvEvenField_mem_zero i),
    bvDerivAntifieldEven_evenField, bvDerivAntifieldEven_evenAntifield_self]; simp
/-- Action of `bvLaplacian` on an odd field–antifield pair `c^a c_a^*`. -/
@[simp] theorem bvLaplacian_oddField_mul_oddAntifield (a : ι₁) :
    bvLaplacian (bvOddField (R := R) (ι₀ := ι₀) a * bvOddAntifield a) = -1 := by
  classical
  rw [bvLaplacian_apply, Finset.sum_eq_zero fun i _ ↦ by
      rw [(isSuperderivation_bvDerivAntifieldEven (R := R) (ι₁ := ι₁) i).leibniz
        (bvOddField_mem_one a), bvDerivAntifieldEven_oddField, bvDerivAntifieldEven_oddAntifield]
      simp,
    Finset.sum_eq_single a (fun b _ hba ↦ by
      rw [(isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) b).leibniz (bvOddField_mem_one a),
        bvDerivFieldOdd_oddAntifield, bvDerivFieldOdd_oddField_of_ne (Ne.symm hba)]; simp)
      (by simp),
    (isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) a).leibniz (bvOddField_mem_one a),
    bvDerivFieldOdd_oddAntifield, bvDerivFieldOdd_oddField_self]; simp
/-- Homogeneous BV derived-bracket identity: `bvBracket F G` is the derivation defect of `Δ`. -/
theorem bvOperator_bvBracket_eq_bvLaplacian_defect {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁}
    (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvBracket F G = koszulSign 1 p • bvLaplacian (F * G) -
      koszulSign 1 p • (bvLaplacian F * G) - F * bvLaplacian G := by
  have hpair : ∀ {D0 D1 : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁},
      IsSuperderivation (bvGrading R ι₀ ι₁) 0 D0 → IsSuperderivation (bvGrading R ι₀ ι₁) 1 D1 →
      D0 F * D1 G + koszulSign 1 p • (D1 F * D0 G) =
        koszulSign 1 p • D0 (D1 (F * G)) - koszulSign 1 p • (D0 (D1 F) * G) - F * D0 (D1 G) :=
    fun {_ D1} hD0 hD1 ↦ by
      rw [hD1.leibniz hF G, map_add, hD0.leibniz (hD1.map_mem hF) G]
      simp only [Units.smul_def, map_zsmul, hD0.leibniz hF (D1 G), koszulSign_zero_left,
        Units.val_one, one_zsmul, smul_add, smul_smul, koszulSign_one_sq]; abel
  rw [bvBracket_of_mem_left hF G, bvLaplacian_apply, bvLaplacian_apply, bvLaplacian_apply]
  simp only [smul_sub, Finset.smul_sum, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  simp_rw [fun i : ι₀ ↦ hpair (isSuperderivation_bvDerivFieldEven i)
      (isSuperderivation_bvDerivAntifieldEven i),
    fun a : ι₁ ↦ (add_comm _ _).trans (hpair (isSuperderivation_bvDerivAntifieldOdd a)
      (isSuperderivation_bvDerivFieldOdd a)), Finset.sum_sub_distrib]; abel
/-- Compatibility of `bvLaplacian` with `bvBracket`: `Δ` is an odd derivation for the bracket. -/
theorem bvLaplacian_bvBracket {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁}
    (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvLaplacian (bvBracket F G) =
      bvBracket (bvLaplacian F) G + koszulSign 1 (p + 1) • bvBracket F (bvLaplacian G) := by
  rw [bvOperator_bvBracket_eq_bvLaplacian_defect hF G, map_sub, map_sub]
  simp only [Units.smul_def, map_zsmul, bvLaplacian_sq_zero, smul_zero, zero_sub]
  have h1 := bvOperator_bvBracket_eq_bvLaplacian_defect (bvLaplacian_mem hF) G
  have h2 := bvOperator_bvBracket_eq_bvLaplacian_defect hF (bvLaplacian G)
  rw [bvLaplacian_sq_zero, zero_mul, smul_zero, sub_zero] at h1
  rw [bvLaplacian_sq_zero, mul_zero, sub_zero] at h2
  rw [h1, h2, show koszulSign 1 (p + 1) = -koszulSign 1 p by fin_cases p <;> decide]
  simp only [Units.smul_def, Units.val_neg, neg_smul, smul_sub, smul_smul, neg_mul,
    koszulSign_one_sq, one_zsmul]; abel
/-- **BV operator induces the Gerstenhaber / odd-Poisson bracket** on `BVAlgebra R ι₀ ι₁`. -/
theorem bvOperator_induces_gerstenhaberBracket :
    (∀ F G : BVAlgebra R ι₀ ι₁, bvBracket F G =
      bvLaplacian (parityInvolution (bvGrading R ι₀ ι₁) F * G) -
        bvLaplacian (parityInvolution (bvGrading R ι₀ ι₁) F) * G - F * bvLaplacian G) ∧
    (∀ {p q : ZMod 2} {F G : BVAlgebra R ι₀ ι₁},
      F ∈ bvGrading R ι₀ ι₁ p → G ∈ bvGrading R ι₀ ι₁ q →
      bvBracket F G ∈ bvGrading R ι₀ ι₁ (p + q + 1)) ∧
    (∀ {p q : ZMod 2} {F G : BVAlgebra R ι₀ ι₁},
      F ∈ bvGrading R ι₀ ι₁ p → G ∈ bvGrading R ι₀ ι₁ q →
      bvBracket G F = -(koszulSign (p + 1) (q + 1) • bvBracket F G)) ∧
    (∀ {p q : ZMod 2} {F G : BVAlgebra R ι₀ ι₁},
      F ∈ bvGrading R ι₀ ι₁ p → G ∈ bvGrading R ι₀ ι₁ q → ∀ H : BVAlgebra R ι₀ ι₁,
      bvBracket F (G * H) = bvBracket F G * H + koszulSign (p + 1) q • (G * bvBracket F H)) ∧
    (∀ {p q : ZMod 2} {F G : BVAlgebra R ι₀ ι₁},
      F ∈ bvGrading R ι₀ ι₁ p → G ∈ bvGrading R ι₀ ι₁ q → ∀ H : BVAlgebra R ι₀ ι₁,
      bvBracket (F * G) H = F * bvBracket G H + koszulSign p q • (G * bvBracket F H)) ∧
    (∀ {p q : ZMod 2} {F G : BVAlgebra R ι₀ ι₁},
      F ∈ bvGrading R ι₀ ι₁ p → G ∈ bvGrading R ι₀ ι₁ q → ∀ H : BVAlgebra R ι₀ ι₁,
      bvBracket F (bvBracket G H) =
        bvBracket (bvBracket F G) H + koszulSign (p + 1) (q + 1) • bvBracket G (bvBracket F H)) ∧
    (∀ {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁}, F ∈ bvGrading R ι₀ ι₁ p → ∀ G : BVAlgebra R ι₀ ι₁,
      bvLaplacian (bvBracket F G) =
        bvBracket (bvLaplacian F) G + koszulSign 1 (p + 1) • bvBracket F (bvLaplacian G)) := by
  refine ⟨fun F G ↦ ?_, fun hF hG ↦ bvBracket_mem hF hG, fun hF hG ↦ bvBracket_skew hF hG,
    fun hF hG H ↦ bvBracket_mul_right hF hG H, fun hF hG H ↦ bvBracket_mul_left hF hG H,
    fun hF hG H ↦ bvBracket_jacobi hF hG H, fun hF G ↦ bvLaplacian_bvBracket hF G⟩
  have hpart : ∀ {p : ZMod 2} {X : BVAlgebra R ι₀ ι₁}, X ∈ bvGrading R ι₀ ι₁ p →
      bvBracket X G = bvLaplacian (parityInvolution (bvGrading R ι₀ ι₁) X * G) -
        bvLaplacian (parityInvolution (bvGrading R ι₀ ι₁) X) * G - X * bvLaplacian G :=
    fun {p X} hX ↦ by
      have hinv : parityInvolution (bvGrading R ι₀ ι₁) X = koszulSign 1 p • X := by
        rcases zmod2_eq p with rfl | rfl
        · rw [parityInvolution_of_mem_zero (bvGrading R ι₀ ι₁) hX, koszulSign_zero_right, one_smul]
        · rw [parityInvolution_of_mem_one (bvGrading R ι₀ ι₁) hX, koszulSign_one_one,
            Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      rw [hinv, Units.smul_def, smul_mul_assoc, map_zsmul, map_zsmul, smul_mul_assoc,
        ← Units.smul_def, ← Units.smul_def]; exact bvOperator_bvBracket_eq_bvLaplacian_defect hX G
  have hdecomp := (proj_zero_add_proj_one (bvGrading R ι₀ ι₁) F).symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [map_add, LinearMap.add_apply, map_add, add_mul, map_add, map_add, add_mul, add_mul,
    hpart (proj_mem (bvGrading R ι₀ ι₁) 0 F), hpart (proj_mem (bvGrading R ι₀ ι₁) 1 F)]; abel
end BVLaplacian
section GerstenhaberBridge
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
/-- A `ℤ`-graded Gerstenhaber algebra structure on a graded algebra `𝒜`. -/
@[expose] def IsGerstenhaberAlgebra (𝒜 : ℤ → Submodule R A) (br : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → br x y ∈ 𝒜 (i + j - 1)) ∧
  (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → br x y = -(((i - 1) * (j - 1)).negOnePow • br y x)) ∧
  (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
    br x (y * z) = br x y * z + ((i - 1) * j).negOnePow • (y * br x z)) ∧
  (∀ {i j k : ℤ} {x y z : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    br (x * y) z = x * br y z + (i * j).negOnePow • (y * br x z)) ∧
  (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
    br x (br y z) = br (br x y) z + ((i - 1) * (j - 1)).negOnePow • br y (br x z))
/-- Definitional unfolding of `IsGerstenhaberAlgebra`. -/
theorem isGerstenhaberAlgebra_def (𝒜 : ℤ → Submodule R A) (br : A →ₗ[R] A →ₗ[R] A) :
    IsGerstenhaberAlgebra 𝒜 br =
    ((∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → br x y ∈ 𝒜 (i + j - 1)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
      br x y = -(((i - 1) * (j - 1)).negOnePow • br y x)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
      br x (y * z) = br x y * z + ((i - 1) * j).negOnePow • (y * br x z)) ∧
    (∀ {i j k : ℤ} {x y z : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      br (x * y) z = x * br y z + (i * j).negOnePow • (y * br x z)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
      br x (br y z) = br (br x y) z + ((i - 1) * (j - 1)).negOnePow • br y (br x z))) := rfl
/-- Logical characterization of `IsGerstenhaberAlgebra`. -/
@[simp, grind =] theorem isGerstenhaberAlgebra_iff {𝒜 : ℤ → Submodule R A}
    {br : A →ₗ[R] A →ₗ[R] A} : IsGerstenhaberAlgebra 𝒜 br ↔
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → br x y ∈ 𝒜 (i + j - 1)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
      br x y = -(((i - 1) * (j - 1)).negOnePow • br y x)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
      br x (y * z) = br x y * z + ((i - 1) * j).negOnePow • (y * br x z)) ∧
    (∀ {i j k : ℤ} {x y z : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      br (x * y) z = x * br y z + (i * j).negOnePow • (y * br x z)) ∧
    (∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ z : A,
      br x (br y z) = br (br x y) z + ((i - 1) * (j - 1)).negOnePow • br y (br x z)) := Iff.rfl
/-- Any BV operator `Δ` on a graded-commutative algebra induces `IsGerstenhaberAlgebra`. -/
theorem tianTodorov_induces_gerstenhaber [IsGradedCommutative 𝒜] {Δ : A →ₗ[R] A}
    (hΔ : IsBVOperator 𝒜 Δ) : IsGerstenhaberAlgebra 𝒜 (tianTodorovBracket 𝒜 Δ) := by
  refine ⟨fun hx hy ↦ hΔ.tianTodorovBracket_mem hx hy, fun hx hy ↦ hΔ.tianTodorovBracket_skew hx hy,
    fun hx hy z ↦ hΔ.tianTodorovBracket_mul hx hy z, fun {i j k x y z} hx hy hz ↦ ?_,
    fun hx hy z ↦ hΔ.tianTodorovBracket_jacobi hx hy z⟩
  have h1 : (((i + j - 1) * (k - 1)).negOnePow : ℤ) * (((k - 1) * (i - 1)).negOnePow : ℤ) *
      (((i + k - 1) * j).negOnePow : ℤ) = ((i * j).negOnePow : ℤ) := by
    simpa only [Units.val_mul] using congr_arg (fun u : ℤˣ ↦ (u : ℤ))
      (show ((i + j - 1) * (k - 1)).negOnePow * ((k - 1) * (i - 1)).negOnePow *
          ((i + k - 1) * j).negOnePow = (i * j).negOnePow by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add,
          show (i + j - 1) * (k - 1) + (k - 1) * (i - 1) + (i + k - 1) * j =
            i * j + 2 * ((i - 1) * (k - 1) + j * (k - 1)) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one])
  have h2 : (((i + j - 1) * (k - 1)).negOnePow : ℤ) * ((((k - 1) * i).negOnePow : ℤ) *
      (((k - 1) * (j - 1)).negOnePow : ℤ)) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congr_arg (fun u : ℤˣ ↦ (u : ℤ))
      (show ((i + j - 1) * (k - 1)).negOnePow *
          (((k - 1) * i).negOnePow * ((k - 1) * (j - 1)).negOnePow) = 1 by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add,
          show (i + j - 1) * (k - 1) + ((k - 1) * i + (k - 1) * (j - 1)) =
            2 * ((i + j - 1) * (k - 1)) by ring, Int.negOnePow_two_mul])
  rw [hΔ.tianTodorovBracket_skew (SetLike.GradedMul.mul_mem hx hy) hz,
    hΔ.tianTodorovBracket_mul hz hx y, hΔ.tianTodorovBracket_skew hz hx,
    hΔ.tianTodorovBracket_skew hz hy]
  simp only [neg_mul, mul_neg, smul_neg, smul_add, neg_add, neg_neg, Units.smul_def,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [IsGradedCommutative.mul_comm_koszul (hΔ.tianTodorovBracket_mem hx hz) hy, Units.smul_def,
    smul_smul, h1, h2, one_zsmul, add_comm]
section DiffBV
variable {d Δ : A →ₗ[R] A}
private theorem diffBV_d_tianTodorovBracket (h : IsDiffBVAlgebra 𝒜 d Δ) (x y : A) :
    d (tianTodorovBracket 𝒜 Δ x y) = tianTodorovBracket 𝒜 Δ (d x) y -
      tianTodorovBracket 𝒜 Δ ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x) (d y) := by
  let f : A →ₗ[R] A := d.comp ((tianTodorovBracket 𝒜 Δ).flip y)
  let g : A →ₗ[R] A := ((tianTodorovBracket 𝒜 Δ).flip y).comp d -
    ((tianTodorovBracket 𝒜 Δ).flip (d y)).comp ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1)
  refine LinearMap.congr_fun ((InternalGrading.ofDecomposition 𝒜).linearMap_ext (f := f) (g := g)
    fun i a ha ↦ ?_) x
  rw [InternalGrading.ofDecomposition_piece] at ha
  simp only [f, g, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.flip_apply]
  rw [h.map_d_tianTodorovBracket ha y,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha 1, one_mul, map_smul,
    LinearMap.smul_apply, show (i - 1).negOnePow = -(i.negOnePow) by
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one],
    Units.smul_def, Units.val_neg, neg_smul, Int.cast_smul_eq_zsmul]; abel
/-- In a differential BV algebra, the Tian–Todorov bracket of two cycles is a cycle. -/
theorem diffBV_tianTodorovBracket_mem_cycles (h : IsDiffBVAlgebra 𝒜 d Δ)
    {x y : A} (hx : x ∈ h.isDGAlgebra.cycles) (hy : y ∈ h.isDGAlgebra.cycles) :
    tianTodorovBracket 𝒜 Δ x y ∈ h.isDGAlgebra.cycles := by
  rw [h.isDGAlgebra.mem_cycles] at hx hy ⊢
  rw [diffBV_d_tianTodorovBracket h, hx, hy, map_zero, LinearMap.zero_apply, map_zero, sub_zero]
private theorem diffBV_bracket_boundaries (h : IsDiffBVAlgebra 𝒜 d Δ) :
    (∀ {x y : A}, x ∈ h.isDGAlgebra.cycles → y ∈ LinearMap.range d →
      tianTodorovBracket 𝒜 Δ x y ∈ LinearMap.range d) ∧
    (∀ {x y : A}, x ∈ LinearMap.range d → y ∈ h.isDGAlgebra.cycles →
      tianTodorovBracket 𝒜 Δ x y ∈ LinearMap.range d) := by
  refine ⟨fun {x _} hx ⟨w, hw⟩ ↦ ?_, fun {_ y} ⟨w, hw⟩ hy ↦ ?_⟩
  · subst hw; rw [h.isDGAlgebra.mem_cycles] at hx
    have hdk : d ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x) = 0 := by
      have hcomp := (InternalGrading.ofDecomposition 𝒜).linearMap_ext
        (f := d.comp ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1))
        (g := -((InternalGrading.ofDecomposition 𝒜).koszulTwist 1).comp d) fun i a ha ↦ by
          rw [InternalGrading.ofDecomposition_piece] at ha
          simp only [LinearMap.comp_apply, LinearMap.neg_apply,
            InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha 1, one_mul, map_smul,
            InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 (h.isDGAlgebra.map_mem ha) 1,
            Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.val_neg, Int.cast_neg,
            neg_smul, neg_neg]
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, hx, map_zero, neg_zero] using
        LinearMap.congr_fun hcomp x
    exact ⟨-tianTodorovBracket 𝒜 Δ ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x) w, by
      rw [map_neg, diffBV_d_tianTodorovBracket h, hdk, map_zero, LinearMap.zero_apply, zero_sub,
        neg_neg, InternalGrading.koszulTwist_koszulTwist]⟩
  · subst hw; rw [h.isDGAlgebra.mem_cycles] at hy
    exact ⟨tianTodorovBracket 𝒜 Δ w _,
      by rw [diffBV_d_tianTodorovBracket h, hy, map_zero, sub_zero]⟩
/-- Descended `R`-bilinear Tian–Todorov Gerstenhaber bracket on `h.isDGAlgebra.Cohomology`. -/
noncomputable def diffBVCohomologyGerstenhaberBracket (h : IsDiffBVAlgebra 𝒜 d Δ) :
    h.isDGAlgebra.Cohomology →ₗ[R] h.isDGAlgebra.Cohomology →ₗ[R] h.isDGAlgebra.Cohomology :=
  let hcb := diffBV_bracket_boundaries h
  let brCyc : h.isDGAlgebra.cycles →ₗ[R] h.isDGAlgebra.cycles →ₗ[R] h.isDGAlgebra.cycles :=
    { toFun := fun x ↦ ⟨⟨fun y ↦ ⟨tianTodorovBracket 𝒜 Δ x.1 y.1,
          diffBV_tianTodorovBracket_mem_cycles h x.2 y.2⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
        fun r _ ↦ Subtype.ext (map_smul _ r _)⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ Subtype.ext
        (congr_arg (fun f ↦ f y.1) (map_add (tianTodorovBracket 𝒜 Δ) _ _))
      map_smul' := fun r _ ↦ LinearMap.ext fun y ↦ Subtype.ext
        (congr_arg (fun f ↦ f y.1) (map_smul (tianTodorovBracket 𝒜 Δ) r _)) }
  let onC := (LinearMap.llcomp R _ _ _
    (Ideal.Quotient.mkₐ R h.isDGAlgebra.boundaries.asIdeal).toLinearMap).comp brCyc
  liftCohomology h.isDGAlgebra
    { toFun := fun x ↦ liftCohomology h.isDGAlgebra (onC x) fun _ hy ↦
        h.isDGAlgebra.quotientMk_eq_zero_iff.mpr
          (h.isDGAlgebra.mem_boundaries.mpr (hcb.1 x.2 (h.isDGAlgebra.mem_boundaries.mp hy)))
      map_add' := fun _ _ ↦ LinearMap.ext fun cy ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective cy
        exact LinearMap.congr_fun (map_add onC _ _) y
      map_smul' := fun r _ ↦ LinearMap.ext fun cy ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective cy
        exact LinearMap.congr_fun (map_smul onC r _) y }
    (fun _ hx ↦ LinearMap.ext fun cy ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective cy
      exact h.isDGAlgebra.quotientMk_eq_zero_iff.mpr
        (h.isDGAlgebra.mem_boundaries.mpr (hcb.2 (h.isDGAlgebra.mem_boundaries.mp hx) y.2)))
/-- Evaluation of `diffBVCohomologyGerstenhaberBracket h` on cohomology classes. -/
@[simp] theorem diffBVCohomologyGerstenhaberBracket_mk (h : IsDiffBVAlgebra 𝒜 d Δ)
    (x y : h.isDGAlgebra.cycles) :
    diffBVCohomologyGerstenhaberBracket h (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal x)
        (Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal y) =
      Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal
        ⟨tianTodorovBracket 𝒜 Δ x.1 y.1, diffBV_tianTodorovBracket_mem_cycles h x.2 y.2⟩ := by rfl
/-- The descended bracket endows `h.isDGAlgebra.Cohomology` with a Gerstenhaber algebra. -/
theorem isGerstenhaberAlgebra_diffBVCohomologyGerstenhaberBracket (h : IsDiffBVAlgebra 𝒜 d Δ) :
    IsGerstenhaberAlgebra h.isDGAlgebra.cohomologyGrading
      (diffBVCohomologyGerstenhaberBracket h) := by
  have : IsGradedCommutative 𝒜 := h.isCommDGAlgebra.isGradedCommutative
  have hG := tianTodorov_induces_gerstenhaber h.isBVOperator
  have hmk := fun {p x} ↦ h.isDGAlgebra.mem_cohomologyGrading (p := p) (x := x)
  have hq : ∀ {a b : h.isDGAlgebra.cycles}, a.1 = b.1 →
      Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal a =
        Ideal.Quotient.mk h.isDGAlgebra.boundaries.asIdeal b := fun e ↦ congr_arg _ (Subtype.ext e)
  refine ⟨fun hcx hcy ↦ ?_, fun hcx hcy ↦ ?_, fun hcx hcy cz ↦ ?_, fun hcx hcy hcz ↦ ?_,
    fun hcx hcy cz ↦ ?_⟩
  · rcases hmk.mp hcx with ⟨_, hxi, rfl⟩; rcases hmk.mp hcy with ⟨_, hyj, rfl⟩
    exact hmk.mpr ⟨_, hG.1 hxi hyj, rfl⟩
  · rcases hmk.mp hcx with ⟨_, hxi, rfl⟩; rcases hmk.mp hcy with ⟨_, hyj, rfl⟩
    simp only [diffBVCohomologyGerstenhaberBracket_mk, Units.smul_def, ← map_zsmul, ← map_neg]
    exact hq (by simpa [Units.smul_def] using hG.2.1 hxi hyj)
  · rcases hmk.mp hcx with ⟨_, hxi, rfl⟩; rcases hmk.mp hcy with ⟨_, hyj, rfl⟩
    rcases Ideal.Quotient.mk_surjective cz with ⟨z, rfl⟩
    simp only [← map_mul, diffBVCohomologyGerstenhaberBracket_mk, Units.smul_def, ← map_zsmul,
      ← map_add]; exact hq (by simpa [Units.smul_def] using hG.2.2.1 hxi hyj z.1)
  · rcases hmk.mp hcx with ⟨_, hxi, rfl⟩; rcases hmk.mp hcy with ⟨_, hyj, rfl⟩
    rcases hmk.mp hcz with ⟨_, hzk, rfl⟩
    simp only [← map_mul, diffBVCohomologyGerstenhaberBracket_mk, Units.smul_def, ← map_zsmul,
      ← map_add]; exact hq (by simpa [Units.smul_def] using hG.2.2.2.1 hxi hyj hzk)
  · rcases hmk.mp hcx with ⟨_, hxi, rfl⟩; rcases hmk.mp hcy with ⟨_, hyj, rfl⟩
    rcases Ideal.Quotient.mk_surjective cz with ⟨z, rfl⟩
    simp only [diffBVCohomologyGerstenhaberBracket_mk, Units.smul_def, ← map_zsmul, ← map_add]
    exact hq (by simpa [Units.smul_def] using hG.2.2.2.2 hxi hyj z.1)
end DiffBV
end GerstenhaberBridge
/-! ### Section 5: Quantum & Classical BV Master Equation Perturbed Differentials -/
section QuantumMasterEquation
variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
/-- The **Quantum BV Master Equation** `{S, S} + 2 ℏ Δ S = 0` on `BVAlgebra R ι₀ ι₁`. -/
@[expose] def IsQuantumMasterEquation (ℏ : R) (S : BVAlgebra R ι₀ ι₁) : Prop :=
  bvBracket S S + (2 : R) • (ℏ • bvLaplacian S) = 0
/-- Definitional unfolding of `IsQuantumMasterEquation`. -/
theorem isQuantumMasterEquation_def (ℏ : R) (S : BVAlgebra R ι₀ ι₁) :
    IsQuantumMasterEquation ℏ S = (bvBracket S S + (2 : R) • (ℏ • bvLaplacian S) = 0) := rfl
/-- Logical characterization of `IsQuantumMasterEquation`. -/
@[simp, grind =] theorem isQuantumMasterEquation_iff {ℏ : R} {S : BVAlgebra R ι₀ ι₁} :
    IsQuantumMasterEquation ℏ S ↔ bvBracket S S + (2 : R) • (ℏ • bvLaplacian S) = 0 := Iff.rfl
/-- At `ℏ = 0`, the quantum master equation reduces to the classical master equation. -/
theorem isQuantumMasterEquation_zero_iff_classical (S : BVAlgebra R ι₀ ι₁) :
    IsQuantumMasterEquation (0 : R) S ↔ IsClassicalMasterEquation S := by
  simp [IsQuantumMasterEquation, isClassicalMasterEquation_iff]
/-- The **quantum BV differential** `δ_Q = {S, -} + ℏ Δ`. -/
@[expose] noncomputable def quantumBVDiff (ℏ : R) (S : BVAlgebra R ι₀ ι₁) :
    BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ := bvBracket S + ℏ • bvLaplacian
/-- Definitional formula for `quantumBVDiff`. -/
theorem quantumBVDiff_def (ℏ : R) (S : BVAlgebra R ι₀ ι₁) :
    quantumBVDiff ℏ S = bvBracket S + ℏ • bvLaplacian := rfl
/-- Pointwise evaluation of `quantumBVDiff`. -/
@[simp] theorem quantumBVDiff_apply (ℏ : R) (S F : BVAlgebra R ι₀ ι₁) :
    quantumBVDiff ℏ S F = bvBracket S F + ℏ • bvLaplacian F := rfl
/-- For an even action `S`, `quantumBVDiff ℏ S` shifts parity by `1`. -/
theorem quantumBVDiff_mem (ℏ : R) {S : BVAlgebra R ι₀ ι₁} (hS : S ∈ bvGrading R ι₀ ι₁ 0)
    {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) :
    quantumBVDiff ℏ S F ∈ bvGrading R ι₀ ι₁ (p + 1) :=
  Submodule.add_mem _ (by simpa only [zero_add] using bvBracket_mem hS hF)
    (Submodule.smul_mem _ _ (bvLaplacian_mem hF))
/-- For an even action `S`, `Δ {S, F} + {S, Δ F} = {Δ S, F}`. -/
theorem bvLaplacian_bvBracket_add_bvBracket_bvLaplacian {S : BVAlgebra R ι₀ ι₁}
    (hS : S ∈ bvGrading R ι₀ ι₁ 0) (F : BVAlgebra R ι₀ ι₁) :
    bvLaplacian (bvBracket S F) + bvBracket S (bvLaplacian F) = bvBracket (bvLaplacian S) F := by
  have h := bvLaplacian_bvBracket hS F
  simp only [zero_add, koszulSign_one_one, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
    one_zsmul] at h; rw [h]; abel
/-- If `2` is invertible and an even `S` solves the QME, `quantumBVDiff ℏ S` squares to zero. -/
theorem quantumBVDiff_comp_self_eq_zero [Invertible (2 : R)] {ℏ : R} {S : BVAlgebra R ι₀ ι₁}
    (hS : S ∈ bvGrading R ι₀ ι₁ 0) (hQME : IsQuantumMasterEquation ℏ S) :
    quantumBVDiff ℏ S ∘ₗ quantumBVDiff ℏ S = 0 := LinearMap.ext fun F ↦ by
  have hjac := bvBracket_jacobi hS hS F
  simp only [zero_add, koszulSign_one_one, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
    one_zsmul] at hjac
  have hbr : bvBracket S (bvBracket S F) = ⅟(2 : R) • bvBracket (bvBracket S S) F := by
    rw [show bvBracket (bvBracket S S) F = (2 : R) • bvBracket S (bvBracket S F) by
      rw [two_smul, show bvBracket (bvBracket S S) F = bvBracket (bvBracket S S) F +
        -(bvBracket S (bvBracket S F)) + bvBracket S (bvBracket S F) by abel, ← hjac],
      invOf_smul_smul]
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    show quantumBVDiff ℏ S (quantumBVDiff ℏ S F) = bvBracket S (bvBracket S F) +
      ℏ • (bvLaplacian (bvBracket S F) + bvBracket S (bvLaplacian F)) by
      simp only [quantumBVDiff_apply, map_add, map_smul, bvLaplacian_sq_zero, smul_zero, add_zero,
        smul_add]; abel, hbr, bvLaplacian_bvBracket_add_bvBracket_bvLaplacian hS F,
    ← invOf_smul_smul (2 : R) (_ + _),
    show (2 : R) • (⅟(2 : R) • bvBracket (bvBracket S S) F + ℏ • bvBracket (bvLaplacian S) F) = 0 by
      rw [smul_add, smul_invOf_smul,
        show bvBracket (bvBracket S S) F + (2 : R) • (ℏ • bvBracket (bvLaplacian S) F) =
          bvBracket (bvBracket S S + (2 : R) • (ℏ • bvLaplacian S)) F by simp,
        isQuantumMasterEquation_iff.mp hQME, map_zero, LinearMap.zero_apply], smul_zero]
section Perturbed
variable [Invertible (2 : R)] {H : Type*} [AddCommGroup H] [Module R H] {dH : Module.End R H}
  {S₀ S₁ : BVAlgebra R ι₀ ι₁}
private theorem bvMasterEquation_perturbation_sq_zero (hS₀ : S₀ ∈ bvGrading R ι₀ ι₁ 0)
    (hS₁ : S₁ ∈ bvGrading R ι₀ ι₁ 0) (hCME₀ : IsClassicalMasterEquation S₀) (ℏ : R)
    (hQME : IsQuantumMasterEquation ℏ (S₀ + S₁)) :
    (bvBracket S₀ + (bvBracket S₁ + ℏ • bvLaplacian)) ∘ₗ
        (bvBracket S₀ + (bvBracket S₁ + ℏ • bvLaplacian)) = (bvBracket S₀) ∘ₗ (bvBracket S₀) := by
  have hd0 : (bvBracket S₀) ∘ₗ (bvBracket S₀) = 0 :=
    LinearMap.ext (hCME₀.isSuperDGAlgebra hS₀).sq_zero
  rw [show bvBracket S₀ + (bvBracket S₁ + ℏ • bvLaplacian) = quantumBVDiff ℏ (S₀ + S₁) by
    rw [quantumBVDiff_def, map_add, add_assoc], hd0]
  exact quantumBVDiff_comp_self_eq_zero (Submodule.add_mem _ hS₀ hS₁) hQME
/-- **BV Master Equation Perturbed Differential Theorem**. -/
theorem bvMasterEquation_perturbedDifferential_sq_zero (hS₀ : S₀ ∈ bvGrading R ι₀ ι₁ 0)
    (hS₁ : S₁ ∈ bvGrading R ι₀ ι₁ 0) (hCME₀ : IsClassicalMasterEquation S₀) (ℏ : R)
    (hQME : IsQuantumMasterEquation ℏ (S₀ + S₁))
    (c : LinearSpecialContraction (bvBracket S₀) dH) :
    c.perturbedDifferential (bvBracket S₁ + ℏ • bvLaplacian) ∘ₗ
      c.perturbedDifferential (bvBracket S₁ + ℏ • bvLaplacian) = 0 :=
  c.perturbedDifferential_comp_perturbedDifferential_eq_zero _
    (bvMasterEquation_perturbation_sq_zero hS₀ hS₁ hCME₀ ℏ hQME)
    (LinearMap.ext (hCME₀.isSuperDGAlgebra hS₀).sq_zero)
/-- Classical specialization (`ℏ = 0`) of `bvMasterEquation_perturbedDifferential_sq_zero`. -/
theorem classicalMasterEquation_perturbedDifferential_sq_zero (hS₀ : S₀ ∈ bvGrading R ι₀ ι₁ 0)
    (hS₁ : S₁ ∈ bvGrading R ι₀ ι₁ 0) (hCME₀ : IsClassicalMasterEquation S₀)
    (hCME : IsClassicalMasterEquation (S₀ + S₁))
    (c : LinearSpecialContraction (bvBracket S₀) dH) :
    c.perturbedDifferential (bvBracket S₁) ∘ₗ c.perturbedDifferential (bvBracket S₁) = 0 := by
  simpa only [zero_smul, add_zero] using bvMasterEquation_perturbedDifferential_sq_zero hS₀ hS₁
    hCME₀ 0 ((isQuantumMasterEquation_zero_iff_classical (S₀ + S₁)).mpr hCME) c
/-- Full homological perturbation lemma for the BV quantum master equation. -/
noncomputable def cochainContractionBVMasterEquationPerturbed (hS₀ : S₀ ∈ bvGrading R ι₀ ι₁ 0)
    (hS₁ : S₁ ∈ bvGrading R ι₀ ι₁ 0) (hCME₀ : IsClassicalMasterEquation S₀) (ℏ : R)
    (hQME : IsQuantumMasterEquation ℏ (S₀ + S₁))
    (c : LinearSpecialContraction (bvBracket S₀) dH)
    (hU : IsUnit (1 + (bvBracket S₁ + ℏ • bvLaplacian) * c.homotopy)) :
    LinearSpecialContraction (bvBracket S₀ + (bvBracket S₁ + ℏ • bvLaplacian))
      (c.perturbedDifferential (bvBracket S₁ + ℏ • bvLaplacian)) :=
  c.perturb (bvBracket S₁ + ℏ • bvLaplacian)
    (bvMasterEquation_perturbation_sq_zero hS₀ hS₁ hCME₀ ℏ hQME) hU
end Perturbed
end QuantumMasterEquation
/-! ### Section 6: Concrete `[Nontrivial]` Witnesses -/
section ConcreteWitnesses
private theorem heisenberg_gen_diff_zero {i : Fin 3} (hi : i ≠ 2) :
    HeisenbergDGA.differential ℚ (HeisenbergDGA.gen ℚ i) = 0 :=
  (HeisenbergDGA.mem_cycles_aInfinityAlgebra ℚ).mp (HeisenbergDGA.gen_mem_cycles ℚ hi)
private theorem heisenberg_deg1_cycle_decomp {a : ExteriorAlgebra ℚ (Fin 3 → ℚ)}
    (ha1 : a ∈ TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 3 → ℚ) 1)
    (hda : HeisenbergDGA.differential ℚ a = 0) :
    ∃ c₀ c₁ : ℚ, a = c₀ • HeisenbergDGA.gen ℚ 0 + c₁ • HeisenbergDGA.gen ℚ 1 := by
  let g := HeisenbergDGA.gen ℚ
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, TauCeti.ExteriorAlgebra.integerGrading_natCast] at ha1
  dsimp only [ExteriorAlgebra.exteriorPower] at ha1; rw [pow_one] at ha1; obtain ⟨f, hf⟩ := ha1
  have hdec : a = f 0 • g 0 + f 1 • g 1 + f 2 • g 2 := by
    conv_lhs => rw [← hf, show f = f 0 • Pi.single 0 1 + f 1 • Pi.single 1 1 + f 2 • Pi.single 2 1
      by ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, g, ← HeisenbergDGA.gen_def]
  have hf2 : f 2 = 0 := by
    rw [hdec] at hda
    simp only [g, map_add, map_smul, heisenberg_gen_diff_zero (i := 0) (by decide),
      heisenberg_gen_diff_zero (i := 1) (by decide), HeisenbergDGA.differential_gen_two ℚ,
      smul_zero, zero_add] at hda
    have hh := congr_arg (HeisenbergDGA.homotopy ℚ) hda
    rw [map_smul, map_zero, HeisenbergDGA.homotopy_gen_zero_mul_gen_one] at hh
    exact (smul_eq_zero.mp hh).resolve_right fun h0 ↦
      (Pi.basisFun ℚ (Fin 3)).ExteriorAlgebra.ne_zero {2}
        ((HeisenbergDGA.monomial_singleton ℚ 2).trans h0)
  exact ⟨f 0, f 1, by rw [hdec, hf2, zero_smul, add_zero]⟩
/-- Concrete `[Nontrivial]` witness for `masseyTripleProduct_via_transferredM3` over `ℚ`. -/
theorem exists_nontrivial_massey_via_transferredM3 :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (_ : Nontrivial A)
      (𝒜 : ℤ → Submodule ℚ A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[ℚ] A) (h : IsDGAlgebra 𝒜 d)
      (z₁ z₂ z₃ : h.Cohomology),
      z₁ ∈ h.cohomologyGrading 1 ∧ z₂ ∈ h.cohomologyGrading 1 ∧ z₃ ∈ h.cohomologyGrading 1 ∧
      z₁ * z₂ = 0 ∧ z₂ * z₃ = 0 ∧
      let Ainf := dga_to_strictAInfinityAlgebra h; let e := dgaCohomologyEquivAInfinity h
      let m₃val := -((1 : ℤ).negOnePow : ℚ) • e.symm (Ainf.minimalModel.m 3 ![e z₁, e z₂, e z₃])
      m₃val ∈ h.masseyProduct (by omega : 2 ≤ 3) ![1, 1, 1] ![z₁, z₂, z₃] ∧
      m₃val ≠ 0 ∧ ¬ h.IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 1, 1] ![z₁, z₂, z₃] := by
  let h := HeisenbergDGA.isDGAlgebra (R := ℚ); let mk := Ideal.Quotient.mk h.boundaries.asIdeal
  let g := HeisenbergDGA.gen ℚ; let ig := HeisenbergDGA.gen_mem_integerGrading ℚ
  let z₀ : h.Cohomology := mk ⟨g 0, h.mem_cycles.mpr (heisenberg_gen_diff_zero (by decide))⟩
  let z₁ : h.Cohomology := mk ⟨g 1, h.mem_cycles.mpr (heisenberg_gen_diff_zero (by decide))⟩
  have hnt : Nontrivial (ExteriorAlgebra ℚ (Fin 3 → ℚ)) := ⟨⟨0, g 0, fun heq ↦
    (Pi.basisFun ℚ (Fin 3)).ExteriorAlgebra.ne_zero {0}
      ((HeisenbergDGA.monomial_singleton ℚ 0).trans heq.symm)⟩⟩
  have hz₀ : z₀ ∈ h.cohomologyGrading 1 := h.mem_cohomologyGrading.mpr ⟨_, ig 0, rfl⟩
  have hz₁ : z₁ ∈ h.cohomologyGrading 1 := h.mem_cohomologyGrading.mpr ⟨_, ig 1, rfl⟩
  have h00 : z₀ * z₀ = 0 := by
    rw [← map_mul, h.quotientMk_eq_zero_iff, h.mem_boundaries]; exact ⟨0, by simp [g,
      HeisenbergDGA.gen_mul_self]⟩
  have h01 : z₀ * z₁ = 0 := by
    rw [← map_mul, h.quotientMk_eq_zero_iff, h.mem_boundaries]; exact ⟨g 2,
      HeisenbergDGA.differential_gen_two ℚ⟩
  have hnot : ¬ h.IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 1, 1] ![z₀, z₀, z₁] := fun htriv ↦ by
    let cp := HeisenbergDGA.cycleProjection ℚ
    have hcd : ∀ w, cp (HeisenbergDGA.differential ℚ w) = 0 := fun w ↦ by
      rw [← LinearMap.comp_apply, HeisenbergDGA.cycleProjection_comp_differential ℚ]; rfl
    obtain ⟨a₁, a₂, a₃, u, v, hT, w, hw⟩ :=
      (h.isTripleMasseyTrivial_iff_exists 1 1 1 z₀ z₀ z₁).mp htriv
    rcases (h.isTripleMasseySystem_iff _ _ _ _ _ _ _ _ _ _ _).mp hT with
      ⟨ha₁, ha₂, ha₃, hu, hv, ⟨hda₁, hcl₁⟩, ⟨hda₂, hcl₂⟩, ⟨hda₃, hcl₃⟩, hdu, hdv⟩
    have hrep : ∀ {i : Fin 3} (hi : i ≠ 2) {a : ExteriorAlgebra ℚ (Fin 3 → ℚ)},
        a ∈ TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 3 → ℚ) 1 →
        ∀ (hda : HeisenbergDGA.differential ℚ a = 0),
        mk ⟨a, h.mem_cycles.mpr hda⟩ = mk ⟨g i, h.mem_cycles.mpr (heisenberg_gen_diff_zero hi)⟩ →
        a = g i := fun {i} hi {a} ha1 hda hcl ↦ by
      obtain ⟨c₀, c₁, ha⟩ := heisenberg_deg1_cycle_decomp ha1 hda
      obtain ⟨w', hw'⟩ := h.mem_boundaries.mp <| h.quotientMk_eq_zero_iff.mp <|
        (show mk (⟨a, h.mem_cycles.mpr hda⟩ -
          ⟨g i, h.mem_cycles.mpr (heisenberg_gen_diff_zero hi)⟩) = 0 by
          rw [map_sub, hcl, sub_self])
      have hP := congr_arg cp hw'
      rw [hcd, Subalgebra.coe_sub, map_sub, HeisenbergDGA.cycleProjection_gen ℚ hi,
        show cp a = a by rw [ha, map_add, map_smul, map_smul,
          HeisenbergDGA.cycleProjection_gen ℚ (by decide),
          HeisenbergDGA.cycleProjection_gen ℚ (by decide)]] at hP; exact sub_eq_zero.mp hP.symm
    obtain rfl := hrep (by decide) ha₁ hda₁ hcl₁; obtain rfl := hrep (by decide) ha₂ hda₂ hcl₂
    obtain rfl := hrep (by decide) ha₃ hda₃ hcl₃
    obtain ⟨c₀, c₁, hu_eq⟩ := heisenberg_deg1_cycle_decomp (by simpa using hu)
      (by simpa [g, HeisenbergDGA.gen_mul_self] using hdu)
    obtain ⟨d₀, d₁, hv_eq⟩ := heisenberg_deg1_cycle_decomp
      (Submodule.add_mem _ (by simpa using hv) (ig 2))
      (by rw [map_add, hdv, HeisenbergDGA.differential_gen_two]; simp [g])
    have hP := congr_arg cp hw; have hv' := eq_sub_of_add_eq hv_eq
    rw [hcd, h.tripleMasseyCocycle_def, hu_eq, hv'] at hP
    simp only [g, cp, show (1 + 1 - 1 : ℤ) = 1 by omega, Int.negOnePow_one, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, mul_sub, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, HeisenbergDGA.gen_mul_self, smul_zero, zero_add, add_zero,
      map_add, map_neg, map_sub, map_smul, HeisenbergDGA.cycleProjection_gen_zero_mul_gen_two ℚ,
      show HeisenbergDGA.cycleProjection ℚ (HeisenbergDGA.gen ℚ 0 * HeisenbergDGA.gen ℚ 1) = 0 by
        rw [← HeisenbergDGA.differential_gen_two ℚ, hcd], neg_zero, zero_sub, neg_neg] at hP
    exact (Pi.basisFun ℚ (Fin 3)).ExteriorAlgebra.ne_zero {0, 2}
      ((HeisenbergDGA.monomial_pair ℚ (by decide : (0 : Fin 3) < 2)).trans hP.symm)
  refine ⟨ExteriorAlgebra ℚ (Fin 3 → ℚ), inferInstance, inferInstance, hnt,
    TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 3 → ℚ),
    TauCeti.ExteriorAlgebra.integerGradedAlgebra ℚ (Fin 3 → ℚ), HeisenbergDGA.differential ℚ, h,
    z₀, z₀, z₁, hz₀, hz₀, hz₁, h00, h01,
    masseyTripleProduct_via_transferredM3 h hz₀ hz₀ hz₁ h00 h01, fun hzero ↦ hnot <|
      (masseyTripleProduct_indeterminacy_iff_transferredM3 h hz₀ hz₀ hz₁ h00 h01).mpr
        ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by
          rw [mul_zero, zero_mul, add_zero, hzero]⟩, hnot⟩
private theorem odd_sandwich_zero {R : Type*} [CommRing R] [Invertible (2 : R)] {ι₀ ι₁ : Type*}
    {a : BVAlgebra R ι₀ ι₁} (ha : a ∈ bvGrading R ι₀ ι₁ 1) (Z : BVAlgebra R ι₀ ι₁) :
    a * Z * a = 0 := by
  have ha2 := mul_self_eq_zero_of_mem_one ha
  have hp : ∀ {q : ZMod 2} {W : BVAlgebra R ι₀ ι₁}, W ∈ bvGrading R ι₀ ι₁ q → a * W * a = 0 :=
    fun {q _} hW ↦ by
      rcases zmod2_eq q with rfl | rfl
      · rw [mul_assoc, (commute_of_mem_zero hW a).eq, ← mul_assoc, ha2, zero_mul]
      · rw [mul_assoc, odd_mul_odd_comm hW ha, mul_neg, ← mul_assoc, ha2, zero_mul, neg_zero]
  rw [← proj_zero_add_proj_one (bvGrading R ι₀ ι₁) Z, mul_add, add_mul,
    hp (proj_mem _ 0 Z), hp (proj_mem _ 1 Z), add_zero]
private theorem bvLaplacian_mul_eq_zero {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}
    [Fintype ι₀] [Fintype ι₁] {p : ZMod 2} {X Y : BVAlgebra R ι₀ ι₁}
    (hX : X ∈ bvGrading R ι₀ ι₁ p) (hΔX : bvLaplacian X = 0) (hΔY : bvLaplacian Y = 0)
    (hbr : bvBracket X Y = 0) : bvLaplacian (X * Y) = 0 := by
  have h := bvOperator_bvBracket_eq_bvLaplacian_defect hX Y
  rw [hbr, hΔX, hΔY, zero_mul, mul_zero, smul_zero, sub_zero, sub_zero] at h
  simpa only [smul_smul, koszulSign_mul_self, one_smul, smul_zero] using
    congr_arg (koszulSign 1 p • ·) h.symm
/-- Concrete `[Nontrivial]` witness for the Quantum BV Master Equation on `BVAlgebra ℚ _ _`. -/
theorem exists_nontrivial_quantumMasterEquation :
    ∃ (S₀ S₁ : BVAlgebra ℚ (Fin 1) (Fin 3)),
      S₀ ∈ bvGrading ℚ (Fin 1) (Fin 3) 0 ∧ S₁ ∈ bvGrading ℚ (Fin 1) (Fin 3) 0 ∧
      IsClassicalMasterEquation S₀ ∧ IsQuantumMasterEquation (1 : ℚ) (S₀ + S₁) ∧
      bvBracket (S₀ + S₁) (S₀ + S₁) ≠ 0 ∧ bvLaplacian (S₀ + S₁) ≠ 0 ∧
      quantumBVDiff (1 : ℚ) (S₀ + S₁) ∘ₗ quantumBVDiff (1 : ℚ) (S₀ + S₁) = 0 := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let A := BVAlgebra ℚ (Fin 1) (Fin 3); let G := bvGrading ℚ (Fin 1) (Fin 3)
  let φ : A := bvEvenField 0; let φs : A := bvEvenAntifield 0
  let c0 : A := bvOddField 0; let c1 : A := bvOddField 1; let c2 : A := bvOddField 2
  let S₀ := φs * c0; let B := φ * c1 * c2; let C := -(S₀ * B); let S₁ := B + C
  have dfe := isSuperderivation_bvDerivFieldEven (R := ℚ) (ι₀ := Fin 1) (ι₁ := Fin 3)
  have dfo := isSuperderivation_bvDerivFieldOdd (R := ℚ) (ι₀ := Fin 1) (ι₁ := Fin 3)
  have dae := isSuperderivation_bvDerivAntifieldEven (R := ℚ) (ι₀ := Fin 1) (ι₁ := Fin 3)
  have dao := isSuperderivation_bvDerivAntifieldOdd (R := ℚ) (ι₀ := Fin 1) (ι₁ := Fin 3)
  have hφ : φ ∈ G 0 := bvEvenField_mem_zero 0; have hφs : φs ∈ G 1 := bvEvenAntifield_mem_one 0
  have hc0 : c0 ∈ G 1 := bvOddField_mem_one 0; have hc1 : c1 ∈ G 1 := bvOddField_mem_one 1
  have hc2 : c2 ∈ G 1 := bvOddField_mem_one 2; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hφc1 : φ * c1 ∈ G 1 := by simpa only [zero_add] using SetLike.GradedMul.mul_mem hφ hc1
  have hS₀_m : S₀ ∈ G 0 := by simpa only [h11] using SetLike.GradedMul.mul_mem hφs hc0
  have hB_m : B ∈ G 0 := by simpa only [h11] using SetLike.GradedMul.mul_mem hφc1 hc2
  have hC_m : C ∈ G 0 :=
    Submodule.neg_mem _ (by simpa only [zero_add] using SetLike.GradedMul.mul_mem hS₀_m hB_m)
  have hS₁_m : S₁ ∈ G 0 := Submodule.add_mem _ hB_m hC_m
  have hΔφ : bvLaplacian φ = 0 := by
    simp [bvLaplacian_apply, φ, bvDerivAntifieldEven_evenField, bvDerivFieldOdd_evenField]
  have hΔφs : bvLaplacian φs = 0 := by
    rw [bvLaplacian_apply, Fin.sum_univ_one]
    simp [φs, bvDerivFieldOdd_evenAntifield, bvDerivAntifieldEven_evenAntifield_self,
      isSuperderivation_map_one (dfe 0)]
  have hΔc : ∀ a : Fin 3, bvLaplacian (bvOddField (R := ℚ) (ι₀ := Fin 1) a) = 0 := fun a ↦ by
    rw [bvLaplacian_apply, Finset.sum_eq_zero fun _ _ ↦ by simp [bvDerivAntifieldEven_oddField],
      Finset.sum_eq_zero fun b _ ↦ by
        by_cases h : a = b
        · subst h; rw [bvDerivFieldOdd_oddField_self]; exact isSuperderivation_map_one (dao a)
        · rw [bvDerivFieldOdd_oddField_of_ne h, map_zero], sub_self]
  have hΔS₀ : bvLaplacian S₀ = 0 := bvLaplacian_mul_eq_zero hφs hΔφs (hΔc 0) (by
    rw [bvBracket_oddField_right hφs 0, bvDerivAntifieldOdd_evenAntifield, neg_zero])
  have hΔB : bvLaplacian B = 0 := bvLaplacian_mul_eq_zero hφc1 (bvLaplacian_mul_eq_zero hφ hΔφ
    (hΔc 1) (by rw [bvBracket_oddField_right hφ 1, bvDerivAntifieldOdd_evenField, neg_zero]))
    (hΔc 2) (by
      rw [bvBracket_oddField_right hφc1 2, (dao 2).leibniz hφ]
      simp [φ, c1, bvDerivAntifieldOdd_evenField, bvDerivAntifieldOdd_oddField])
  have hbr_even : ∀ {X Y : A}, X ∈ G 0 → bvBracket X Y = bvLaplacian (X * Y) - bvLaplacian X * Y -
      X * bvLaplacian Y := fun hX ↦ by
    simpa only [koszulSign_zero_right, one_smul] using
      bvOperator_bvBracket_eq_bvLaplacian_defect hX _
  have hbr0 : ∀ {X Y : A}, X ∈ G 0 → X * Y = 0 → bvLaplacian X * Y = 0 → X * bvLaplacian Y = 0 →
      bvBracket X Y = 0 := fun hX h1 h2 h3 ↦ by rw [hbr_even hX, h1, h2, h3, map_zero]; simp
  have hS₀_sq : S₀ * S₀ = 0 := by rw [show S₀ * S₀ = φs * (c0 * φs * c0) by
    simp only [S₀, mul_assoc], odd_sandwich_zero hc0, mul_zero]
  have hB_sq : B * B = 0 := by rw [show B * B = (φ * c1) * (c2 * (φ * c1) * c2) by
    simp only [B, mul_assoc], odd_sandwich_zero hc2, mul_zero]
  have hCME₀ : IsClassicalMasterEquation S₀ :=
    isClassicalMasterEquation_iff.mpr (hbr0 hS₀_m hS₀_sq (by simp [hΔS₀]) (by simp [hΔS₀]))
  have hBB : bvBracket B B = 0 := hbr0 hB_m hB_sq (by simp [hΔB]) (by simp [hΔB])
  have hS₀B : bvBracket S₀ B = -bvLaplacian C := by rw [hbr_even hS₀_m, hΔS₀, hΔB, zero_mul,
    mul_zero, sub_zero, sub_zero, show S₀ * B = -C by simp only [C, neg_neg], map_neg]
  have hΔC_eq : bvLaplacian C = -(c0 * c1 * c2) := neg_inj.mp <| hS₀B.symm.trans <| by
    rw [bvBracket_mul_right hS₀_m hφc1 c2, bvBracket_mul_right hS₀_m hφ c1,
      bvBracket_evenField_right hS₀_m 0, bvBracket_oddField_right hS₀_m 1,
      bvBracket_oddField_right hS₀_m 2]
    simp only [S₀, koszulSign_zero_right, koszulSign_one_one, one_smul, neg_neg,
      (dae 0).leibniz hφs, (dao 1).leibniz hφs, (dao 2).leibniz hφs, φs, c0,
      bvDerivAntifieldEven_evenAntifield_self, bvDerivAntifieldEven_oddField,
      bvDerivAntifieldOdd_evenAntifield, bvDerivAntifieldOdd_oddField, one_mul, mul_zero,
      smul_zero, add_zero, zero_mul, neg_zero]
  have hB_ΔC : B * bvLaplacian C = 0 := by rw [hΔC_eq, mul_neg,
    show B * (c0 * c1 * c2) = (φ * c1) * (c2 * (c0 * c1) * c2) by simp only [B, mul_assoc],
    odd_sandwich_zero hc2, mul_zero, neg_zero]
  have hS₀C : bvBracket S₀ C = 0 := hbr0 hS₀_m (by simp [C, ← mul_assoc, hS₀_sq]) (by simp [hΔS₀])
    (by rw [hΔC_eq, mul_neg, show S₀ * (c0 * c1 * c2) = φs * (c0 * c0) * c1 * c2 by
      simp only [S₀, mul_assoc], mul_self_eq_zero_of_mem_one hc0]; simp)
  have hBC : bvBracket B C = 0 := hbr0 hB_m (by rw [show B * C = -(S₀ * (B * B)) by
    simp only [C, mul_neg, ← mul_assoc, (commute_of_mem_zero hB_m S₀).eq], hB_sq]; simp)
    (by simp [hΔB]) hB_ΔC
  have hC_ΔC : C * bvLaplacian C = 0 := by
    simp only [C, neg_mul, mul_assoc, hB_ΔC, mul_zero, neg_zero]
  have hCC : bvBracket C C = 0 := hbr0 hC_m (by
    simp only [C, neg_mul_neg, ← mul_assoc]; rw [show S₀ * B * S₀ = S₀ * S₀ * B by
      rw [mul_assoc, (commute_of_mem_zero hB_m S₀).eq, ← mul_assoc], hS₀_sq, zero_mul, zero_mul])
    (by rw [← (commute_of_mem_zero hC_m _).eq, hC_ΔC]) hC_ΔC
  have hbr_symm : ∀ {X Y : A}, X ∈ G 0 → Y ∈ G 0 → bvBracket Y X = bvBracket X Y := fun hX hY ↦ by
    rw [bvBracket_skew hX hY]; simp [Units.smul_def]
  have hΔS : bvLaplacian (S₀ + S₁) = bvLaplacian C := by
    simp only [S₁, map_add, hΔS₀, hΔB, zero_add]
  have hbrS : bvBracket (S₀ + S₁) (S₀ + S₁) = -((2 : ℚ) • bvLaplacian (S₀ + S₁)) := by
    simp only [S₁, map_add, LinearMap.add_apply, isClassicalMasterEquation_iff.mp hCME₀, hBB, hCC,
      hS₀C, hBC, hbr_symm hS₀_m hB_m, hbr_symm hS₀_m hC_m, hbr_symm hB_m hC_m, zero_add, add_zero,
      hS₀B, hΔS, two_smul]; abel
  have hQME : IsQuantumMasterEquation (1 : ℚ) (S₀ + S₁) := by
    rw [isQuantumMasterEquation_iff, one_smul, hbrS, neg_add_cancel]
  have hΔS_ne : bvLaplacian (S₀ + S₁) ≠ 0 := fun hzero ↦ by
    let df := bvDerivFieldOdd (R := ℚ) (ι₀ := Fin 1) (ι₁ := Fin 3)
    have hp : df 2 (df 1 (df 0 (bvLaplacian (S₀ + S₁)))) = -1 := by
      rw [hΔS, hΔC_eq, map_neg, map_neg, map_neg, (dfo 0).leibniz
        (by simpa only [h11] using SetLike.GradedMul.mul_mem hc0 hc1), (dfo 0).leibniz hc0]
      simp [df, c0, c1, c2, bvDerivFieldOdd_oddField_self, (dfo 1).leibniz hc1,
        bvDerivFieldOdd_oddField_of_ne (by decide : (1 : Fin 3) ≠ 0),
        bvDerivFieldOdd_oddField_of_ne (by decide : (2 : Fin 3) ≠ 0),
        bvDerivFieldOdd_oddField_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hval := congr_arg (semiFreeEval (0 : Fin 1 ⊕ Fin 3 → ℚ))
      (hp.symm.trans (by rw [hzero, map_zero, map_zero, map_zero])); simp at hval
  have hbrS_ne : bvBracket (S₀ + S₁) (S₀ + S₁) ≠ 0 := fun hzero ↦ by
    rw [hbrS, neg_eq_zero] at hzero
    exact hΔS_ne (by simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0),
      one_smul, smul_zero] using congr_arg (fun x : A ↦ (2⁻¹ : ℚ) • x) hzero)
  exact ⟨S₀, S₁, hS₀_m, hS₁_m, hCME₀, hQME, hbrS_ne, hΔS_ne,
    quantumBVDiff_comp_self_eq_zero (Submodule.add_mem _ hS₀_m hS₁_m) hQME⟩
end ConcreteWitnesses
end HomologicalAlgebra.AInfinityContractionInterop
