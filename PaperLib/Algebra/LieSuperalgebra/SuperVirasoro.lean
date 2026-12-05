module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Virasoro.Basic

/-!
# The N = 1 Super Virasoro and Centerless Super Virasoro Lie Superalgebras

Constructs the `N = 1` super Virasoro Lie superalgebras `PaperLib.LieSuperalgebra.SuperVirasoro K s`
(`s ∈ {ramond, neveuSchwarz}`) over any commutative `ℚ`-algebra `K` and their centerless quotients
`PaperLib.LieSuperalgebra.CenterlessSuperVirasoro K s`, together with their `ZMod 2`-gradings,
canonical bases, fermionic 2-cocycles, `LieSuperalgebra` structures, centers, perfectness, and the
zero-mode `osp(1|2)` subsuperalgebra in the Neveu--Schwarz sector.

## Main definitions

* `PaperLib.LieSuperalgebra.SuperVirasoro.Sector`, `PaperLib.LieSuperalgebra.SuperVirasoro`:
  sector tag (`ramond`, `neveuSchwarz`), carrier `Virasoro K × (ℤ →₀ K)`, generators `L`, `C`, `G`,
  canonical basis `basis`, and `ZMod 2`-grading `grading`.
* `PaperLib.LieSuperalgebra.SuperVirasoro.oddCentralCoeff`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.instLieSuperalgebra`: fermionic central-extension
  2-cocycle and `LieSuperalgebra` structure on `SuperVirasoro K s`.
* `PaperLib.LieSuperalgebra.SuperVirasoro.ospOneTwoSubmodule`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.instLieSuperalgebraOspOneTwo`: the `(3|2)` zero-mode
  `osp(1|2)` graded Lie subsuperalgebra in the Neveu--Schwarz sector.
* `PaperLib.LieSuperalgebra.CenterlessSuperVirasoro`,
  `PaperLib.LieSuperalgebra.CenterlessSuperVirasoro.instLieSuperalgebra`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.toCenterless`: centerless `N = 1` super Virasoro Lie
  superalgebra and canonical central quotient homomorphism.

## Main results

* `PaperLib.LieSuperalgebra.SuperVirasoro.oddCentralCoeff_jacobi`: cross-Jacobi cocycle identity.
* `PaperLib.LieSuperalgebra.SuperVirasoro.centerSubmodule_eq_span_C`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.centerSubmodule_eq_bot_iff`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.derivedSubmodule_eq_top`:
  center characterization (`K · C`) and perfectness of `SuperVirasoro K s`.
* `PaperLib.LieSuperalgebra.SuperVirasoro.ospOneTwo_sl2_relations`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.ospOneTwo_even_odd_relations`,
  `PaperLib.LieSuperalgebra.SuperVirasoro.bracket_mem_ospOneTwoSubmodule`: `osp(1|2)` bracket
  relations and closure in `SuperVirasoro K .neveuSchwarz`.
* `PaperLib.LieSuperalgebra.SuperVirasoro.ker_toCenterless`,
  `PaperLib.LieSuperalgebra.CenterlessSuperVirasoro.mem_centerSubmodule_eq_bot`,
  `PaperLib.LieSuperalgebra.CenterlessSuperVirasoro.derivedSubmodule_eq_top`: central quotient
  theorem, trivial center, and perfectness of `CenterlessSuperVirasoro K s`.

## References

* P. Ramond, *Dual Theory for Free Fermions*, Phys. Rev. D **3** (1971), 2415--2418.
* V. G. Kac, *Lie superalgebras*, Adv. Math. **26** (1977), 8--96.
* P. Goddard, A. Kent, and D. Olive, *Unitary representations of the Virasoro and super-Virasoro
  algebras*, Comm. Math. Phys. **103** (1986), 105--119.
* D. Friedan, E. Martinec, and S. Shenker, *Conformal invariance, supersymmetry and string theory*,
  Nucl. Phys. B **271** (1986), 93--165.
* V. G. Kac, *Vertex Algebras for Beginners*, Univ. Lecture Ser. **10**, AMS, 1998.
* K. Iohara and Y. Koga, *Representation Theory of the Virasoro Algebra*, Springer, 2011.
-/

public section
open LieSuperalgebra
open Superalgebra
open LieAlgebra (Virasoro)
namespace PaperLib
namespace LieSuperalgebra

/-! ### 1. Sectors and the Super Virasoro Carrier -/
namespace SuperVirasoro
/-- Sector of an `N = 1` super Virasoro algebra: Ramond (`ramond`) or Neveu-Schwarz. -/
inductive Sector | ramond | neveuSchwarz deriving DecidableEq, Repr, Inhabited

namespace Sector
/-- Rational mode shift: `0` for Ramond and `1 / 2` for Neveu-Schwarz. -/
def shift : Sector → ℚ | ramond => 0 | neveuSchwarz => 1 / 2

theorem shift_def (s : Sector) :
    s.shift = match s with | ramond => 0 | neveuSchwarz => 1 / 2 := by rfl

@[simp, grind =] theorem shift_ramond : ramond.shift = 0 := by rfl

@[simp, grind =] theorem shift_neveuSchwarz : neveuSchwarz.shift = 1 / 2 := by rfl

/-- Twice the rational mode shift: `0` for Ramond and `1` for Neveu-Schwarz. -/
def twiceShift : Sector → ℤ | ramond => 0 | neveuSchwarz => 1

theorem twiceShift_def (s : Sector) :
    s.twiceShift = match s with | ramond => 0 | neveuSchwarz => 1 := by rfl

@[simp, grind =] theorem twiceShift_ramond : ramond.twiceShift = 0 := by rfl

@[simp, grind =] theorem twiceShift_neveuSchwarz : neveuSchwarz.twiceShift = 1 := by rfl

/-- Rational fermionic mode index `i + s.shift` attached to `i : ℤ`. -/
def oddIndex (s : Sector) (i : ℤ) : ℚ := (i : ℚ) + s.shift

theorem oddIndex_def (s : Sector) (i : ℤ) : s.oddIndex i = (i : ℚ) + s.shift := by rfl

@[simp, grind =] theorem oddIndex_ramond (i : ℤ) : ramond.oddIndex i = i := by
  rw [oddIndex_def, shift_ramond, add_zero]

@[simp, grind =] theorem oddIndex_neveuSchwarz (i : ℤ) :
    neveuSchwarz.oddIndex i = (i : ℚ) + 1 / 2 := by rw [oddIndex_def, shift_neveuSchwarz]

/-- Integer index `-i - s.twiceShift` opposite to `i : ℤ`. -/
def negOddIndex (s : Sector) (i : ℤ) : ℤ := -i - s.twiceShift

theorem negOddIndex_def (s : Sector) (i : ℤ) : s.negOddIndex i = -i - s.twiceShift := by rfl

@[simp, grind =] theorem negOddIndex_ramond (i : ℤ) : negOddIndex ramond i = -i := by
  rw [negOddIndex_def, twiceShift_ramond, sub_zero]

@[simp, grind =] theorem negOddIndex_neveuSchwarz (i : ℤ) :
    negOddIndex neveuSchwarz i = -i - 1 := by rw [negOddIndex_def, twiceShift_neveuSchwarz]

theorem twiceShift_cast (s : Sector) : (s.twiceShift : ℚ) = 2 * s.shift := by cases s <;> norm_num

@[simp, grind =] theorem oddIndex_add (s : Sector) (m i : ℤ) :
    s.oddIndex (m + i) = (m : ℚ) + s.oddIndex i := by simp [oddIndex_def]; ring

theorem oddIndex_add_oddIndex (s : Sector) (i j : ℤ) :
    s.oddIndex i + s.oddIndex j = (i + j + s.twiceShift : ℤ) := by cases s <;> norm_num; ring

@[simp, grind =] theorem oddIndex_negOddIndex (s : Sector) (i : ℤ) :
    s.oddIndex (s.negOddIndex i) = -s.oddIndex i := by cases s <;> simp; ring

@[simp, grind =] theorem negOddIndex_negOddIndex (s : Sector) (i : ℤ) :
    s.negOddIndex (s.negOddIndex i) = i := by rw [negOddIndex_def, negOddIndex_def]; omega

theorem add_add_twiceShift_eq_zero_iff (s : Sector) (i j : ℤ) :
    i + j + s.twiceShift = 0 ↔ j = s.negOddIndex i := by rw [negOddIndex_def]; omega
end Sector
end SuperVirasoro

/-- The `N = 1` super Virasoro Lie superalgebra over `K` in sector `s`. -/
@[ext]
structure SuperVirasoro (K : Type*) [CommRing K] (s : SuperVirasoro.Sector) where
  /-- Even (bosonic) Virasoro component. -/
  even : Virasoro K
  /-- Odd (fermionic) mode coefficients indexed by `i : ℤ`. -/
  odd : ℤ →₀ K

namespace SuperVirasoro
section LinearStructure
variable {K : Type*} [CommRing K] {s : Sector}
/-- Componentwise additive commutative group and `K`-module operations on `SuperVirasoro K s`. -/
noncomputable instance instZero : Zero (SuperVirasoro K s) := ⟨⟨0, 0⟩⟩

noncomputable instance instAdd : Add (SuperVirasoro K s) :=
  ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩

noncomputable instance instNeg : Neg (SuperVirasoro K s) := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩

noncomputable instance instSub : Sub (SuperVirasoro K s) :=
  ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩

noncomputable instance instNSMul : SMul ℕ (SuperVirasoro K s) :=
  ⟨fun n x ↦ ⟨n • x.even, n • x.odd⟩⟩

noncomputable instance instZSMul : SMul ℤ (SuperVirasoro K s) :=
  ⟨fun z x ↦ ⟨z • x.even, z • x.odd⟩⟩

noncomputable instance instSMul : SMul K (SuperVirasoro K s) :=
  ⟨fun r x ↦ ⟨r • x.even, r • x.odd⟩⟩

noncomputable instance instInhabited : Inhabited (SuperVirasoro K s) := ⟨0⟩

/-- Componentwise additive commutative group structure on `SuperVirasoro K s`. -/
noncomputable instance instAddCommGroup : AddCommGroup (SuperVirasoro K s) :=
  Function.Injective.addCommGroup (fun x : SuperVirasoro K s ↦ (x.even, x.odd))
    (fun _ _ h ↦ SuperVirasoro.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `K`-module structure on `SuperVirasoro K s`. -/
noncomputable instance instModule : Module K (SuperVirasoro K s) :=
  Function.Injective.module K
    ⟨⟨fun x : SuperVirasoro K s ↦ (x.even, x.odd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SuperVirasoro.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

section Accessors
variable (x y : SuperVirasoro K s) (r : K) (z : ℤ)
@[simp, grind =] theorem zero_even : (0 : SuperVirasoro K s).even = 0 := by rfl

@[simp, grind =] theorem zero_odd : (0 : SuperVirasoro K s).odd = 0 := by rfl

@[simp, grind =] theorem add_even : (x + y).even = x.even + y.even := by rfl

@[simp, grind =] theorem add_odd : (x + y).odd = x.odd + y.odd := by rfl

@[simp, grind =] theorem neg_even : (-x).even = -x.even := by rfl

@[simp, grind =] theorem neg_odd : (-x).odd = -x.odd := by rfl

@[simp, grind =] theorem sub_even : (x - y).even = x.even - y.even := by rfl

@[simp, grind =] theorem sub_odd : (x - y).odd = x.odd - y.odd := by rfl

@[simp, grind =] theorem smul_even : (r • x).even = r • x.even := by rfl

@[simp, grind =] theorem smul_odd : (r • x).odd = r • x.odd := by rfl

@[simp, grind =] theorem zsmul_even : (z • x).even = z • x.even := by rfl

@[simp, grind =] theorem zsmul_odd : (z • x).odd = z • x.odd := by rfl
end Accessors

variable (K s)
/-- The `m`-th bosonic Virasoro generator `L_m` (`m ∈ ℤ`) of `SuperVirasoro K s`. -/
noncomputable def L (m : ℤ) : SuperVirasoro K s := ⟨Virasoro.L K m, 0⟩

theorem L_def (m : ℤ) : L K s m = ⟨Virasoro.L K m, 0⟩ := by rfl

@[simp, grind =] theorem L_even (m : ℤ) : (L K s m).even = Virasoro.L K m := by rfl

@[simp, grind =] theorem L_odd (m : ℤ) : (L K s m).odd = 0 := by rfl

/-- The canonical central generator `C` of `SuperVirasoro K s`. -/
def C : SuperVirasoro K s := ⟨Virasoro.c K, 0⟩

theorem C_def : C K s = ⟨Virasoro.c K, 0⟩ := by rfl

@[simp, grind =] theorem C_even : (C K s).even = Virasoro.c K := by rfl

@[simp, grind =] theorem C_odd : (C K s).odd = 0 := by rfl

/-- The `i`-th fermionic generator `G_{i + s.shift}` (`i ∈ ℤ`) of `SuperVirasoro K s`. -/
noncomputable def G (i : ℤ) : SuperVirasoro K s := ⟨0, Finsupp.single i 1⟩

theorem G_def (i : ℤ) : G K s i = ⟨0, Finsupp.single i 1⟩ := by rfl

@[simp, grind =] theorem G_even (i : ℤ) : (G K s i).even = 0 := by rfl

@[simp, grind =] theorem G_odd (i : ℤ) : (G K s i).odd = Finsupp.single i 1 := by rfl

/-- `SuperVirasoro K s` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (SuperVirasoro K s) :=
  ⟨⟨C K s, 0, fun h ↦ one_ne_zero (α := K) <| by
    simpa [C_even, zero_even] using congrArg (fun x : SuperVirasoro K s ↦ x.even.central) h⟩⟩

theorem L_ne_zero [Nontrivial K] (m : ℤ) : L K s m ≠ 0 := fun h ↦ by
  simpa using congrArg (fun x : SuperVirasoro K s ↦ x.even.mode m) h

theorem C_ne_zero [Nontrivial K] : C K s ≠ 0 := fun h ↦ by
  simpa using congrArg (fun x : SuperVirasoro K s ↦ x.even.central) h

theorem G_ne_zero [Nontrivial K] (i : ℤ) : G K s i ≠ 0 := fun h ↦ by
  simpa using congrArg (fun x : SuperVirasoro K s ↦ x.odd i) h
variable {K s}

/-- Coefficient of the bosonic generator `L K s m` in `x : SuperVirasoro K s`. -/
def evenCoeff (x : SuperVirasoro K s) (m : ℤ) : K := -x.even.mode m

theorem evenCoeff_def (x : SuperVirasoro K s) (m : ℤ) : evenCoeff x m = -x.even.mode m := by rfl
section EvenCoeff
variable (x y : SuperVirasoro K s) (r : K) (m n i : ℤ)
@[simp, grind =] theorem evenCoeff_zero :
    evenCoeff (0 : SuperVirasoro K s) m = 0 := by simp [evenCoeff_def]

@[simp, grind =] theorem evenCoeff_add :
    evenCoeff (x + y) m = evenCoeff x m + evenCoeff y m := by simp [evenCoeff_def]; abel

@[simp, grind =] theorem evenCoeff_smul :
    evenCoeff (r • x) m = r * evenCoeff x m := by simp [evenCoeff_def]

@[simp, grind =] theorem evenCoeff_L : evenCoeff (L K s m) n = if n = m then 1 else 0 := by
  simp [evenCoeff_def, Finsupp.single_apply, eq_comm]

@[simp, grind =] theorem evenCoeff_C : evenCoeff (C K s) n = 0 := by simp [evenCoeff_def]

@[simp, grind =] theorem evenCoeff_G : evenCoeff (G K s i) n = 0 := by simp [evenCoeff_def]
end EvenCoeff

variable (K s)
/-- Canonical linear equivalence `SuperVirasoro K s ≃ₗ[K] LieAlgebra.Virasoro K × (ℤ →₀ K)`. -/
def toProdLinearEquiv : SuperVirasoro K s ≃ₗ[K] (Virasoro K × (ℤ →₀ K)) where
  toFun x := (x.even, x.odd); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : SuperVirasoro K s) :
    toProdLinearEquiv K s x = (x.even, x.odd) := by rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : Virasoro K × (ℤ →₀ K)) :
    (toProdLinearEquiv K s).symm p = ⟨p.1, p.2⟩ := by rfl

private noncomputable def virasoroNegEquiv : Virasoro K ≃ₗ[K] Virasoro K where
  toFun v := ⟨-v.mode, v.central⟩; invFun v := ⟨-v.mode, v.central⟩
  left_inv _ := Virasoro.ext (neg_neg _) rfl; right_inv _ := Virasoro.ext (neg_neg _) rfl
  map_add' _ _ := Virasoro.ext (by simp; abel) rfl; map_smul' _ _ := Virasoro.ext (by simp) rfl

/-- Canonical `K`-basis of `SuperVirasoro K s` indexed by `Option ℤ ⊕ ℤ`. -/
noncomputable def basis : Module.Basis (Option ℤ ⊕ ℤ) K (SuperVirasoro K s) :=
  (((Virasoro.basis K).map (virasoroNegEquiv K)).prod
    (Finsupp.basisSingleOne (R := K) (ι := ℤ))).map (toProdLinearEquiv K s).symm

@[simp, grind =] theorem basis_inl_some (m : ℤ) : basis K s (Sum.inl (some m)) = L K s m := by
  simp [basis, virasoroNegEquiv, SuperVirasoro.ext_iff, Virasoro.ext_iff]

@[simp, grind =] theorem basis_inl_none : basis K s (Sum.inl none) = C K s := by
  simp [basis, virasoroNegEquiv, SuperVirasoro.ext_iff, Virasoro.ext_iff]

@[simp, grind =] theorem basis_inr (i : ℤ) : basis K s (Sum.inr i) = G K s i := by
  simp [basis, G_def]

@[simp, grind =] theorem basis_repr_inl_some (x : SuperVirasoro K s) (m : ℤ) :
    (basis K s).repr x (Sum.inl (some m)) = evenCoeff x m := by
  simp [basis, virasoroNegEquiv, evenCoeff_def]

@[simp, grind =] theorem basis_repr_inl_none (x : SuperVirasoro K s) :
    (basis K s).repr x (Sum.inl none) = x.even.central := by simp [basis, virasoroNegEquiv]

@[simp, grind =] theorem basis_repr_inr (x : SuperVirasoro K s) (i : ℤ) :
    (basis K s).repr x (Sum.inr i) = x.odd i := by simp [basis]

/-- `SuperVirasoro K s` is a free `K`-module. -/
instance instModuleFree : Module.Free K (SuperVirasoro K s) := Module.Free.of_basis (basis K s)
variable {K s}
/-- Every `x : SuperVirasoro K s` decomposes as a finite combination of `L K s m`, `C`, `G`. -/
theorem eq_sum (x : SuperVirasoro K s) :
    x = (-x.even.mode).sum (fun m r ↦ r • L K s m) + x.even.central • C K s +
      x.odd.sum (fun i r ↦ r • G K s i) := by
  have hev (g : ℤ → SuperVirasoro K s) (t) : (∑ m ∈ t, g m).even = ∑ m ∈ t, (g m).even :=
    map_sum (⟨⟨even, rfl⟩, fun _ _ ↦ rfl⟩ : SuperVirasoro K s →+ _) g t
  have hod (g : ℤ → SuperVirasoro K s) (t) : (∑ i ∈ t, g i).odd = ∑ i ∈ t, (g i).odd :=
    map_sum (⟨⟨odd, rfl⟩, fun _ _ ↦ rfl⟩ : SuperVirasoro K s →+ _) g t
  refine SuperVirasoro.ext ?_ ?_
  · rw [add_even, add_even, Finsupp.sum, Finsupp.sum, hev, hev, smul_even, C_even,
      Finset.sum_eq_zero (s := x.odd.support) (fun _ _ ↦ by simp), add_zero, Finsupp.support_neg,
      Finset.sum_congr rfl fun m _ ↦ show ((-x.even.mode) m • L K s m).even =
        x.even.mode m • Virasoro.d K m by simp [neg_smul, ← smul_neg]]
    exact Virasoro.eq_sum_d_add_smul_c x.even
  · rw [add_odd, add_odd, Finsupp.sum, Finsupp.sum, hod, hod,
      Finset.sum_eq_zero (s := (-x.even.mode).support) (fun _ _ ↦ by simp), smul_odd, C_odd,
      smul_zero, add_zero, zero_add]
    simpa [Finsupp.sum, Finsupp.smul_single] using (Finsupp.sum_single x.odd).symm

/-- Two `K`-linear maps out of `SuperVirasoro K s` coincide if they agree on generators. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : SuperVirasoro K s →ₗ[K] M} (hL : ∀ m : ℤ, f (L K s m) = g (L K s m))
    (hC : f (C K s) = g (C K s)) (hG : ∀ i : ℤ, f (G K s i) = g (G K s i)) : f = g := by
  apply (basis K s).ext; rintro ((_ | m) | i) <;> simp [hL, hC, hG]
end LinearStructure

/-! ### 2. ZMod 2 Grading, Odd Central Cocycle, and Lie Superalgebra Instance -/
section Grading
variable (K : Type*) [CommRing K] (s : Sector)
/-- The canonical `ZMod 2`-grading on `SuperVirasoro K s`. -/
noncomputable def grading : ZMod 2 → Submodule K (SuperVirasoro K s) :=
  comapGrading (prodGrading K (Virasoro K) (ℤ →₀ K)) (toProdLinearEquiv K s)

theorem grading_def (i : ZMod 2) : grading K s i =
    comapGrading (prodGrading K (Virasoro K) (ℤ →₀ K)) (toProdLinearEquiv K s) i := by rfl

/-- Internal direct-sum decomposition of `SuperVirasoro K s`. -/
noncomputable instance instDecompositionGrading : DirectSum.Decomposition (grading K s) :=
  (funext (grading_def K s)).symm ▸
    instDecompositionComapGrading (prodGrading K (Virasoro K) (ℤ →₀ K)) (toProdLinearEquiv K s)
variable {K s}
@[simp, grind =] theorem mem_grading_zero_iff {x : SuperVirasoro K s} :
    x ∈ grading K s 0 ↔ x.odd = 0 := by
  rw [grading_def, mem_comapGrading_iff, mem_prodGrading_zero_iff]; rfl

@[simp, grind =] theorem mem_grading_one_iff {x : SuperVirasoro K s} :
    x ∈ grading K s 1 ↔ x.even = 0 := by
  rw [grading_def, mem_comapGrading_iff, mem_prodGrading_one_iff]; rfl

theorem L_mem_grading_zero (m : ℤ) : L K s m ∈ grading K s 0 := by simp

theorem C_mem_grading_zero : C K s ∈ grading K s 0 := by simp

theorem G_mem_grading_one (i : ℤ) : G K s i ∈ grading K s 1 := by simp

private lemma eq_zero_of_grading_zero {M : Type*} [AddCommGroup M] [Module K M]
    {f : SuperVirasoro K s →ₗ[K] M} {x : SuperVirasoro K s} (hx : x ∈ grading K s 0)
    (hL : ∀ m, f (L K s m) = 0) (hC : f (C K s) = 0) : f x = 0 := by
  rw [eq_sum x, mem_grading_zero_iff.mp hx, Finsupp.sum_zero_index, add_zero, Finsupp.sum]
  simp [map_add, map_smul, map_sum, hL, hC]

private lemma eq_zero_of_grading_one {M : Type*} [AddCommGroup M] [Module K M]
    {f : SuperVirasoro K s →ₗ[K] M} {x : SuperVirasoro K s} (hx : x ∈ grading K s 1)
    (hG : ∀ i, f (G K s i) = 0) : f x = 0 := by
  rw [eq_sum x, mem_grading_one_iff.mp hx, Virasoro.zero_mode, neg_zero,
    Finsupp.sum_zero_index, Virasoro.zero_central, Finsupp.sum]
  simp [map_smul, map_sum, hG]
end Grading

/-- The rational odd-odd central-extension 2-cocycle scalar `((s.oddIndex i)^2 - 1/4) / 3`. -/
def oddCentralCoeff (s : Sector) (i : ℤ) : ℚ := ((s.oddIndex i) ^ 2 - 1 / 4) / 3

theorem oddCentralCoeff_def (s : Sector) (i : ℤ) :
    oddCentralCoeff s i = ((s.oddIndex i) ^ 2 - 1 / 4) / 3 := by rfl

@[simp, grind =] theorem oddCentralCoeff_ramond_zero :
    oddCentralCoeff Sector.ramond 0 = -(1 / 12) := by rw [oddCentralCoeff_def]; norm_num

@[simp, grind =] theorem oddCentralCoeff_neveuSchwarz_zero :
    oddCentralCoeff Sector.neveuSchwarz 0 = 0 := by rw [oddCentralCoeff_def]; norm_num

@[simp, grind =] theorem oddCentralCoeff_neveuSchwarz_neg_one :
    oddCentralCoeff Sector.neveuSchwarz (-1) = 0 := by rw [oddCentralCoeff_def]; norm_num

/-- Symmetry of `oddCentralCoeff` under `negOddIndex`. -/
theorem oddCentralCoeff_negOddIndex (s : Sector) (i : ℤ) :
    oddCentralCoeff s (s.negOddIndex i) = oddCentralCoeff s i := by
  rw [oddCentralCoeff_def, oddCentralCoeff_def, Sector.oddIndex_negOddIndex]; ring

/-- Cross-Jacobi cocycle identity linking `oddCentralCoeff` and `Virasoro.centralCoeff`. -/
theorem oddCentralCoeff_jacobi (s : Sector) {m i j : ℤ} (h : m + i + j + s.twiceShift = 0) :
    ((m : ℚ) / 2 - s.oddIndex i) * oddCentralCoeff s (m + i) +
      ((m : ℚ) / 2 - s.oddIndex j) * oddCentralCoeff s i = 2 * Virasoro.centralCoeff m := by
  rw [show j = -m - i - s.twiceShift by omega, oddCentralCoeff_def, oddCentralCoeff_def,
    Virasoro.centralCoeff_def, Sector.oddIndex_add, Sector.oddIndex_def, Sector.oddIndex_def]
  push_cast; rw [s.twiceShift_cast]; ring

/-- Closed form for `oddCentralCoeff` in the Neveu--Schwarz sector. -/
theorem oddCentralCoeff_neveuSchwarz (i : ℤ) :
    oddCentralCoeff Sector.neveuSchwarz i = ((i : ℚ) ^ 2 + i) / 3 := by
  rw [oddCentralCoeff_def, Sector.oddIndex_neveuSchwarz]; ring

/-- Closed form for `oddCentralCoeff` in the Ramond sector. -/
theorem oddCentralCoeff_ramond (i : ℤ) :
    oddCentralCoeff Sector.ramond i = ((i : ℚ) ^ 2 - 1 / 4) / 3 := by
  rw [oddCentralCoeff_def, Sector.oddIndex_ramond]

/-- In the Neveu--Schwarz sector, `oddCentralCoeff` vanishes iff `i = 0 ∨ i = -1`. -/
theorem oddCentralCoeff_neveuSchwarz_eq_zero_iff (i : ℤ) :
    oddCentralCoeff Sector.neveuSchwarz i = 0 ↔ i = 0 ∨ i = -1 := by
  rw [oddCentralCoeff_neveuSchwarz]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  rcases mul_eq_zero.mp (by linarith : (i : ℚ) * ((i : ℚ) + 1) = 0) with hi | hi1
  exacts [.inl (Int.cast_eq_zero.mp hi), .inr (by exact_mod_cast eq_neg_of_add_eq_zero_left hi1)]

/-- In the Ramond sector, `oddCentralCoeff` never vanishes. -/
theorem oddCentralCoeff_ramond_ne_zero (i : ℤ) : oddCentralCoeff Sector.ramond i ≠ 0 := by
  rw [oddCentralCoeff_ramond]; intro h
  have hsq : (2 * i) ^ 2 = 1 := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  exact Int.not_even_one (hsq ▸ (⟨2 * i ^ 2, by ring⟩ : Even ((2 * i) ^ 2)))

/-- Symmetry of `oddCentralCoeff` under `i + j + s.twiceShift = 0`. -/
theorem oddCentralCoeff_symm {s : Sector} {i j : ℤ} (h : i + j + s.twiceShift = 0) :
    oddCentralCoeff s j = oddCentralCoeff s i := by
  rw [(s.add_add_twiceShift_eq_zero_iff i j).mp h, oddCentralCoeff_negOddIndex]

section LieSuperalgebraStructure
variable {K : Type*} [CommRing K] {s : Sector}
private noncomputable def jacobiTri
    (br : SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s) (ε : K) :
    SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s :=
  LinearMap.mk₂ K (fun x y ↦ (br x).comp (br y) - br (br x y) - ε • (br y).comp (br x))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, sub_eq_add_neg]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_sub, smul_comm ε])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, sub_eq_add_neg]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_sub, smul_comm ε])

private lemma jacobiTri_apply
    (br : SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s)
    (ε : K) (x y z : SuperVirasoro K s) :
    jacobiTri br ε x y z = br x (br y z) - br (br x y) z - ε • br y (br x z) := rfl
variable [Algebra ℚ K]
private lemma sub_sub_alg_smul_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    {a b c : ℚ} {v : M} (h : a - b - c = 0) :
    algebraMap ℚ K a • v - algebraMap ℚ K b • v - algebraMap ℚ K c • v = 0 := by
  rw [← sub_smul, ← sub_smul, ← map_sub, ← map_sub, h, map_zero, zero_smul]

private lemma sv_jacobi (br : SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s)
    (hCL : ∀ x, br (C K s) x = 0) (hCR : ∀ x, br x (C K s) = 0)
    (hLL : ∀ m n, br (L K s m) (L K s n) = (m - n) • L K s (m + n) +
      if m + n = 0 then algebraMap ℚ K (Virasoro.centralCoeff m) • C K s else 0)
    (hLG : ∀ m i, br (L K s m) (G K s i) =
      algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i))
    (hGL : ∀ i m, br (G K s i) (L K s m) =
      -algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i))
    (hGG : ∀ i j, br (G K s i) (G K s j) = (2 : K) • L K s (i + j + s.twiceShift) +
      if i + j + s.twiceShift = 0 then algebraMap ℚ K (oddCentralCoeff s i) • C K s else 0)
    (hLLj : ∀ m n k, jacobiTri br 1 (L K s m) (L K s n) (L K s k) = 0)
    (hmem : ∀ {i j x y}, x ∈ grading K s i → y ∈ grading K s j → br x y ∈ grading K s (i + j))
    (hskew : ∀ {i j x y},
      x ∈ grading K s i → y ∈ grading K s j → br x y = -(koszulSign i j • br y x))
    {i j : ZMod 2} {x y : SuperVirasoro K s} (z : SuperVirasoro K s)
    (hx : x ∈ grading K s i) (hy : y ∈ grading K s j) :
    br x (br y z) = br (br x y) z + koszulSign i j • br y (br x z) := by
  have hC_L (p : Prop) [Decidable p] (q : ℚ) w :
      br (if p then algebraMap ℚ K q • C K s else 0) w = 0 := by split_ifs <;> simp [hCL]
  have hC_R (p : Prop) [Decidable p] (q : ℚ) w :
      br w (if p then algebraMap ℚ K q • C K s else 0) = 0 := by split_ifs <;> simp [hCR]
  have hC3 (ε a b) : jacobiTri br ε a b (C K s) = 0 := by simp [jacobiTri_apply, hCR]
  have hj {ε a b c} (h : jacobiTri br ε a b c = 0) :
      br a (br b c) = br (br a b) c + ε • br b (br a c) := by
    rw [jacobiTri_apply, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h; exact h
  have h01 {a b : SuperVirasoro K s} (ha : a ∈ grading K s 0) (hb : b ∈ grading K s 1) (w) :
      br a (br b w) = br (br a b) w + br b (br a w) := by
    rw [← one_smul K (br b (br a w))]
    refine hj (eq_zero_of_grading_zero (f := ((jacobiTri br 1).flip b).flip w) ha
      (fun m ↦ eq_zero_of_grading_one (f := (jacobiTri br 1 (L K s m)).flip w) hb fun i ↦
        LinearMap.congr_fun (linearMap_ext (f := jacobiTri br 1 (L K s m) (G K s i)) (g := 0)
          (fun n ↦ ?_) (hC3 1 _ _) fun j ↦ ?_) w) (by simp [jacobiTri_apply, hCL]))
    · rw [jacobiTri_apply, one_smul]; simp only [LinearMap.zero_apply, hGL, hLG, hLL, map_add,
        hC_R, add_zero, ← Int.cast_smul_eq_zsmul K, map_smul, LinearMap.smul_apply,
        ← map_intCast (algebraMap ℚ K), smul_smul, show m + (n + i) = m + n + i by omega,
        show n + (m + i) = m + n + i by omega, ← map_neg, ← map_mul]
      exact sub_sub_alg_smul_eq_zero <| by
        rw [Sector.oddIndex_add, Sector.oddIndex_add]; push_cast; ring
    · rw [jacobiTri_apply, one_smul]; simp only [LinearMap.zero_apply, hGG, hLG, map_add,
        map_smul, LinearMap.smul_apply, hC_R, add_zero, hLL, smul_add, add_assoc,
        show i + (m + (j + s.twiceShift)) = m + (i + (j + s.twiceShift)) by omega]
      rw [← add_zero (0 : SuperVirasoro K s), show ∀ u v w p q r : SuperVirasoro K s,
        (u + v) - (w + p) - (q + r) = (u - w - q) + (v - p - r) from fun _ _ _ _ _ _ ↦ by abel]
      refine congrArg₂ (· + ·) (by
        simp only [← Int.cast_smul_eq_zsmul K, ← map_ofNat (algebraMap ℚ K) 2,
          ← map_intCast (algebraMap ℚ K), smul_smul, ← map_mul]
        exact sub_sub_alg_smul_eq_zero <| by
          have hs := s.oddIndex_add_oddIndex i j; push_cast at hs ⊢; linarith) ?_
      by_cases hsum : m + (i + (j + s.twiceShift)) = 0
      · simp only [hsum, ↓reduceIte, smul_smul, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
        exact sub_sub_alg_smul_eq_zero <| by
          linarith [oddCentralCoeff_jacobi s (by omega : m + i + j + s.twiceShift = 0)]
      · simp [hsum]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [koszulSign_zero_left, one_smul, ← one_smul K (br y (br x z))]
    refine hj (eq_zero_of_grading_zero (f := ((jacobiTri br 1).flip y).flip z) hx
      (fun m ↦ eq_zero_of_grading_zero (f := (jacobiTri br 1 (L K s m)).flip z) hy
        (fun n ↦ LinearMap.congr_fun (linearMap_ext (f := jacobiTri br 1 (L K s m) (L K s n))
          (g := 0) (hLLj m n) (hC3 1 _ _) fun i ↦ ?_) z)
        (by simp [jacobiTri_apply, hCL, hCR])) (by simp [jacobiTri_apply, hCL]))
    rw [jacobiTri_apply, one_smul]; simp only [LinearMap.zero_apply, hLG, hLL, map_add,
      LinearMap.add_apply, hC_L, add_zero, ← Int.cast_smul_eq_zsmul K, map_smul,
      LinearMap.smul_apply, ← map_intCast (algebraMap ℚ K), smul_smul, ← map_mul,
      show m + (n + i) = m + n + i by omega, show n + (m + i) = m + n + i by omega]
    exact sub_sub_alg_smul_eq_zero <| by
      rw [Sector.oddIndex_add, Sector.oddIndex_add]; push_cast; ring
  · rw [koszulSign_zero_left, one_smul]; exact h01 hx hy z
  · rw [koszulSign_zero_right, one_smul, hskew hx hy, koszulSign_zero_right, one_smul,
      map_neg, LinearMap.neg_apply, h01 hy hx z]; abel
  · rw [koszulSign_one_one, Units.neg_smul, one_smul, ← neg_one_smul K (br y (br x z))]
    refine hj (eq_zero_of_grading_one (f := ((jacobiTri br (-1)).flip y).flip z) hx fun i ↦
      eq_zero_of_grading_one (f := (jacobiTri br (-1) (G K s i)).flip z) hy fun j ↦
        LinearMap.congr_fun (linearMap_ext (f := jacobiTri br (-1) (G K s i) (G K s j)) (g := 0)
          (fun m ↦ ?_) (hC3 (-1) _ _) fun k ↦ ?_) z)
    · have hLsk {k b} (hb : b ∈ grading K s k) : br (L K s m) b = -br b (L K s m) := by
        rw [hskew (L_mem_grading_zero m) hb, koszulSign_zero_left, one_smul]
      have hm := h01 (L_mem_grading_zero m) (G_mem_grading_one i) (G K s j)
      have s2 := hskew (hmem (L_mem_grading_zero (K := K) (s := s) m) (G_mem_grading_one i))
        (G_mem_grading_one j)
      simp only [zero_add, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at s2
      rw [hLsk (hmem (G_mem_grading_one i) (G_mem_grading_one j)), s2, hLsk (G_mem_grading_one i),
        hLsk (G_mem_grading_one j), map_neg, map_neg] at hm
      rw [jacobiTri_apply, neg_smul, one_smul, sub_neg_eq_add, LinearMap.zero_apply,
        sub_eq_add_neg, hm]; abel
    · rw [jacobiTri_apply, neg_smul, one_smul, sub_neg_eq_add]; simp only [LinearMap.zero_apply,
        hGG, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hC_L, hC_R, add_zero,
        hGL, hLG, add_assoc, ← map_ofNat (algebraMap ℚ K) 2, smul_smul, ← map_neg, ← map_mul,
        show j + (k + (s.twiceShift + i)) = i + (j + (k + s.twiceShift)) by omega,
        show i + (j + (s.twiceShift + k)) = i + (j + (k + s.twiceShift)) by omega,
        show i + (k + (s.twiceShift + j)) = i + (j + (k + s.twiceShift)) by omega]
      rw [← sub_smul, ← add_smul, ← map_sub, ← map_add,
        ← zero_smul K (G K s (i + (j + (k + s.twiceShift))))]
      congr 2; rw [← map_zero (algebraMap ℚ K)]; congr 1
      simp only [Sector.oddIndex_def]; push_cast; rw [s.twiceShift_cast]; ring

variable (K s)
/-- The Lie superalgebra structure on `SuperVirasoro K s` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieSuperalgebra : LieSuperalgebra K (grading K s) :=
  let brLG : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) := Finsupp.lsum K fun m ↦
    LinearMap.toSpanSingleton K _ <| Finsupp.lsum K fun i ↦ LinearMap.toSpanSingleton K _
      (algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • Finsupp.single (m + i) 1)
  let brGG : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] Virasoro K := Finsupp.lsum K fun i ↦
    LinearMap.toSpanSingleton K _ <| Finsupp.lsum K fun j ↦ LinearMap.toSpanSingleton K _
      ((2 : K) • Virasoro.L K (i + j + s.twiceShift) + if i + j + s.twiceShift = 0 then
        algebraMap ℚ K (oddCentralCoeff s i) • Virasoro.c K else 0)
  let br : SuperVirasoro K s →ₗ[K] SuperVirasoro K s →ₗ[K] SuperVirasoro K s := LinearMap.mk₂ K
    (fun x y ↦ ⟨⁅x.even, y.even⁆ + brGG x.odd y.odd,
      brLG (-x.even.mode) y.odd - brLG (-y.even.mode) x.odd⟩)
    (fun _ _ _ ↦ SuperVirasoro.ext (by simp [add_lie, map_add]; abel) (by simp [map_add]; abel))
    (fun _ _ _ ↦ SuperVirasoro.ext (by simp [smul_lie, map_smul])
      (by simp [Virasoro.smul_mode, ← smul_neg, map_smul, sub_eq_add_neg]))
    (fun _ _ _ ↦ SuperVirasoro.ext (by simp [lie_add, map_add]; abel) (by simp [map_add]; abel))
    (fun _ _ _ ↦ SuperVirasoro.ext (by simp [lie_smul, map_smul])
      (by simp [Virasoro.smul_mode, ← smul_neg, map_smul, sub_eq_add_neg]))
  have hmem {i j : ZMod 2} {x y : SuperVirasoro K s}
      (hx : x ∈ grading K s i) (hy : y ∈ grading K s j) : br x y ∈ grading K s (i + j) := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp [br, show (1 : ZMod 2) + 1 = 0 by decide] at hx hy ⊢ <;> simp [hx, hy]
  have hskew {i j : ZMod 2} {x y : SuperVirasoro K s} (hx : x ∈ grading K s i)
      (hy : y ∈ grading K s j) : br x y = -(koszulSign i j • br y x) := by
    have hGGc (f g : ℤ →₀ K) : brGG f g = brGG g f := by
      suffices h : brGG = brGG.flip from LinearMap.congr_fun (LinearMap.congr_fun h f) g
      refine Module.Basis.ext Finsupp.basisSingleOne fun i ↦
        Module.Basis.ext Finsupp.basisSingleOne fun j ↦ by
          change brGG (Finsupp.single i 1) (Finsupp.single j 1) =
            brGG (Finsupp.single j 1) (Finsupp.single i 1)
          simp only [brGG, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
          rw [add_comm j i]; congr 1
          by_cases hsum : i + j + s.twiceShift = 0
          · simp [(s.add_add_twiceShift_eq_zero_iff i j).mp hsum, oddCentralCoeff_negOddIndex]
          · simp [hsum]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading_zero_iff, mem_grading_one_iff] at hx hy
    · simp [br, hx, hy, lie_skew, SuperVirasoro.ext_iff]
    · simp [br, koszulSign_zero_left, hx, hy, SuperVirasoro.ext_iff]
    · simp [br, koszulSign_zero_right, hx, hy, SuperVirasoro.ext_iff]
    · simp [br, koszulSign_one_one, hx, hy, hGGc]
  { bracket := br
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ hmem hx hy
    bracket_skew := fun {_ _ _ _} hx hy ↦ hskew hx hy
    bracket_jacobi := fun {_ _ _ _} z hx hy ↦ by
      refine sv_jacobi br
        (fun x ↦ SuperVirasoro.ext (by simp [br, Virasoro.lie_c_left]) (by simp [br]))
        (fun x ↦ SuperVirasoro.ext (by simp [br, Virasoro.lie_c_right]) (by simp [br]))
        (fun m n ↦ SuperVirasoro.ext (by simp [br, Virasoro.lie_L]; split_ifs <;> simp [C_def])
          (by split_ifs <;> simp [br]))
        (fun m i ↦ SuperVirasoro.ext (by simp [br]) (by simp [br, brLG, G_def]))
        (fun i m ↦ SuperVirasoro.ext (by simp [br]) (by simp [br, brLG, G_def]))
        (fun i j ↦ SuperVirasoro.ext (by simp [br, brGG]; split_ifs <;> simp [C_def])
          (by split_ifs <;> simp [br]))
        (fun m n k ↦ SuperVirasoro.ext (by
          simp only [jacobiTri_apply, one_smul, br, LinearMap.mk₂_apply, L_even, L_odd,
            map_zero, add_zero, sub_even, zero_even]; rw [leibniz_lie]; abel)
          (by simp [jacobiTri_apply, br]))
        hmem hskew z hx hy }

@[simp, grind =] theorem bracket_L_L (m n : ℤ) :
    bracket (grading K s) (L K s m) (L K s n) = (m - n) • L K s (m + n) +
      if m + n = 0 then algebraMap ℚ K (Virasoro.centralCoeff m) • C K s else 0 := by
  dsimp only [bracket]; exact SuperVirasoro.ext
    (by simp [Virasoro.lie_L]; split_ifs <;> simp [C_def]) (by split_ifs <;> simp)

@[simp, grind =] theorem bracket_L_G (m i : ℤ) : bracket (grading K s) (L K s m) (G K s i) =
    algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i) := by
  dsimp only [bracket]; exact SuperVirasoro.ext (by simp) (by simp [G_def])

@[simp, grind =] theorem bracket_G_L (i m : ℤ) : bracket (grading K s) (G K s i) (L K s m) =
    -algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i) := by
  dsimp only [bracket]; exact SuperVirasoro.ext (by simp) (by simp [G_def])

@[simp, grind =] theorem bracket_G_G (i j : ℤ) :
    bracket (grading K s) (G K s i) (G K s j) = (2 : K) • L K s (i + j + s.twiceShift) +
      if i + j + s.twiceShift = 0 then algebraMap ℚ K (oddCentralCoeff s i) • C K s else 0 := by
  dsimp only [bracket]; exact SuperVirasoro.ext
    (by simp; split_ifs <;> simp [C_def]) (by split_ifs <;> simp)

@[simp, grind =] theorem bracket_C_left (x : SuperVirasoro K s) :
    bracket (grading K s) (C K s) x = 0 := by
  dsimp only [bracket]; exact SuperVirasoro.ext (by simp [Virasoro.lie_c_left]) (by simp)

@[simp, grind =] theorem bracket_C_right (x : SuperVirasoro K s) :
    bracket (grading K s) x (C K s) = 0 := by
  dsimp only [bracket]; exact SuperVirasoro.ext (by simp [Virasoro.lie_c_right]) (by simp)

theorem bracket_L_L_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) :
    bracket (grading K s) (L K s m) (L K s n) = (m - n) • L K s (m + n) := by simp [h]

theorem bracket_G_L_eq_neg (i m : ℤ) :
    bracket (grading K s) (G K s i) (L K s m) =
      -bracket (grading K s) (L K s m) (G K s i) := by
  rw [bracket_G_L, bracket_L_G, neg_smul]

theorem bracket_G_G_of_add_ne_zero {i j : ℤ} (h : i + j + s.twiceShift ≠ 0) :
    bracket (grading K s) (G K s i) (G K s j) = (2 : K) • L K s (i + j + s.twiceShift) := by
  simp [h]

theorem bracket_G_self (i : ℤ) :
    bracket (grading K s) (G K s i) (G K s i) = (2 : K) • L K s (2 * i + s.twiceShift) +
      if 2 * i + s.twiceShift = 0 then algebraMap ℚ K (oddCentralCoeff s i) • C K s else 0 := by
  rw [bracket_G_G, two_mul]

theorem bracket_G_self_neveuSchwarz (i : ℤ) :
    bracket (grading K .neveuSchwarz) (G K .neveuSchwarz i) (G K .neveuSchwarz i) =
      (2 : K) • L K .neveuSchwarz (2 * i + 1) := by
  rw [bracket_G_self, Sector.twiceShift_neveuSchwarz,
    ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]

theorem bracket_G_zero_ramond :
    bracket (grading K .ramond) (G K .ramond 0) (G K .ramond 0) =
      (2 : K) • L K .ramond 0 + algebraMap ℚ K (-(1 / 12)) • C K .ramond := by simp
variable {K s}
/-- On `Virasoro K × {0}`, `bracket` coincides with the Virasoro Lie bracket. -/
theorem bracket_even_even (e₁ e₂ : Virasoro K) :
    bracket (grading K s) ⟨e₁, 0⟩ ⟨e₂, 0⟩ = ⟨⁅e₁, e₂⁆, 0⟩ := by
  dsimp only [bracket]; exact SuperVirasoro.ext (by simp) (by simp)

theorem bracket_self_even (e : Virasoro K) :
    bracket (grading K s) ⟨e, 0⟩ ⟨e, 0⟩ = 0 := by
  rw [bracket_even_even, lie_self]; rfl

theorem bracket_ne_zero [Nontrivial K] : bracket (grading K s) ≠ 0 := fun h ↦ by
  have hv := LinearMap.congr_fun (LinearMap.congr_fun h (L K s 0)) (L K s 1)
  simp only [LinearMap.zero_apply, bracket_L_L, show (0 + 1 : ℤ) ≠ 0 by omega, ↓reduceIte,
    add_zero, zero_sub, neg_one_zsmul, neg_eq_zero] at hv
  exact one_ne_zero (α := K) <| by
    simpa [L_even, zero_even] using congrArg (fun x : SuperVirasoro K s ↦ x.even.mode 1) hv
end LieSuperalgebraStructure

/-! ### 3. Center and Perfectness of `SuperVirasoro K s` -/
section CenterAndPerfect
variable {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}
private lemma inv_rat_smul_rat_smul {M : Type*} [AddCommGroup M] [Module K M]
    {q : ℚ} (hq : q ≠ 0) (v : M) : algebraMap ℚ K q⁻¹ • (algebraMap ℚ K q • v) = v := by
  rw [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]

private lemma eq_zero_of_rat_mul {q : ℚ} (hq : q ≠ 0) {a : K}
    (h : algebraMap ℚ K q * a = 0) : a = 0 := by
  have h1 := congrArg (algebraMap ℚ K q⁻¹ * ·) h
  rwa [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1

private lemma odd_bracket_L_zero (x : SuperVirasoro K s) (i : ℤ) :
    (bracket (grading K s) (L K s 0) x).odd i = algebraMap ℚ K (-s.oddIndex i) * x.odd i :=
  let π : SuperVirasoro K s →ₗ[K] K :=
    (Finsupp.lapply i).comp ((LinearMap.snd K _ _).comp (toProdLinearEquiv K s).toLinearMap)
  LinearMap.congr_fun (linearMap_ext (f := π.comp (bracket (grading K s) (L K s 0)))
    (g := algebraMap ℚ K (-s.oddIndex i) • π) (fun _ ↦ by simp [π]) (by simp [π]) fun j ↦ by
      simp [π, Finsupp.single_apply, eq_comm]; split_ifs with h
      · simp [h, Algebra.smul_def]
      · simp) x

private lemma evenCoeff_bracket_G_zero (x : SuperVirasoro K s) :
    evenCoeff (bracket (grading K s) x (G K s 0)) s.twiceShift = (2 : K) * x.odd 0 :=
  LinearMap.congr_fun (linearMap_ext
    (f := ⟨⟨fun v ↦ evenCoeff (bracket (grading K s) v (G K s 0)) s.twiceShift,
      fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩)
    (g := (2 : K) • (Finsupp.lapply 0).comp
      ((LinearMap.snd K _ _).comp (toProdLinearEquiv K s).toLinearMap))
    (fun _ ↦ by simp) (by simp) fun i ↦ by simp; split_ifs with h <;> simp [h]) x

private lemma odd_eq_zero_of_brackets {x : SuperVirasoro K s}
    (hG : evenCoeff (bracket (grading K s) x (G K s 0)) s.twiceShift = 0)
    (hL : ∀ i : ℤ, (bracket (grading K s) (L K s 0) x).odd i = 0) : x.odd = 0 :=
  Finsupp.ext fun i ↦ by
    by_cases hi : s.oddIndex i = 0
    · have hi0 : i = 0 := by cases s with | ramond => simpa using hi | neveuSchwarz =>
        exact absurd (by rw [Sector.oddIndex_neveuSchwarz] at hi; exact_mod_cast
          (by linarith : (2 * i + 1 : ℚ) = 0) : (2 * i + 1 : ℤ) = 0) (by omega)
      exact hi0 ▸ eq_zero_of_rat_mul (by norm_num : (2 : ℚ) ≠ 0) (by
        simpa [evenCoeff_bracket_G_zero, ← map_ofNat (algebraMap ℚ K) 2] using hG)
    · exact eq_zero_of_rat_mul (neg_ne_zero.mpr hi) (by simpa [odd_bracket_L_zero] using hL i)

/-- An element `x : SuperVirasoro K s` lies in the center iff `x.even.mode = 0 ∧ x.odd = 0`. -/
theorem mem_centerSubmodule_iff {x : SuperVirasoro K s} :
    x ∈ centerSubmodule (grading K s) ↔ x.even.mode = 0 ∧ x.odd = 0 := by
  rw [LieSuperalgebra.mem_centerSubmodule_iff]; refine ⟨fun hx ↦ ?_, fun ⟨hm, ho⟩ y ↦ ?_⟩
  · have hodd : x.odd = 0 := odd_eq_zero_of_brackets (by rw [hx (G K s 0), evenCoeff_zero])
      fun i ↦ by rw [bracket_skew_of_mem_zero_left _ (L_mem_grading_zero 0) x, hx (L K s 0),
        neg_zero, zero_odd, Finsupp.zero_apply]
    refine ⟨Virasoro.mem_center_iff.mp (by
      rw [LieModule.mem_maxTrivSubmodule]; intro y
      have hbr := congrArg even (hx ⟨y, 0⟩)
      rw [show x = ⟨x.even, 0⟩ from SuperVirasoro.ext rfl hodd] at hbr
      simp only [bracket, LinearMap.mk₂_apply, zero_even, map_zero, add_zero] at hbr
      rw [← lie_skew, hbr, neg_zero]), hodd⟩
  · rw [show x = x.even.central • C K s from SuperVirasoro.ext
      (Virasoro.ext (by simp [hm]) (by simp)) (by simp [ho]), map_smul,
      LinearMap.smul_apply, bracket_C_left, smul_zero]
variable (K s)
/-- The central generator `C K s` belongs to the center of `SuperVirasoro K s`. -/
theorem C_mem_centerSubmodule : C K s ∈ centerSubmodule (grading K s) :=
  mem_centerSubmodule_iff.mpr ⟨Virasoro.c_mode K, C_odd K s⟩

/-- The center of `SuperVirasoro K s` equals the `K`-linear span of `{C K s}`. -/
theorem centerSubmodule_eq_span_C : centerSubmodule (grading K s) = Submodule.span K {C K s} := by
  ext x; rw [mem_centerSubmodule_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨hm, ho⟩ ↦ ⟨x.even.central, SuperVirasoro.ext (Virasoro.ext (by simp [hm])
    (by simp)) (by simp [ho])⟩, fun ⟨_, hr⟩ ↦ by subst hr; simp [Virasoro.c_mode]⟩

/-- The center of `SuperVirasoro K s` is trivial if and only if `K` is a subsingleton. -/
theorem centerSubmodule_eq_bot_iff :
    centerSubmodule (grading K s) = ⊥ ↔ Subsingleton K := by
  refine ⟨fun h ↦ ?_, fun _ ↦ eq_bot_iff.mpr fun x _ ↦ SuperVirasoro.ext
    (Virasoro.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) (Subsingleton.elim _ _)⟩
  by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
  have hc : C K s ∈ centerSubmodule (grading K s) := C_mem_centerSubmodule K s
  rw [h, Submodule.mem_bot] at hc
  exact one_ne_zero (α := K) <| by
    simpa [C_even, zero_even] using congrArg (fun x : SuperVirasoro K s ↦ x.even.central) hc

/-- `SuperVirasoro K s` is perfect: its derived submodule equals `⊤`. -/
theorem derivedSubmodule_eq_top : derivedSubmodule (grading K s) = ⊤ := by
  rw [eq_top_iff]; intro x _; set D := derivedSubmodule (grading K s)
  have hbr := bracket_mem_derivedSubmodule (grading K s)
  have hgen {q : ℚ} (hq : q ≠ 0) {v w : SuperVirasoro K s} (hw : w ∈ D)
      (heq : w = algebraMap ℚ K q • v) : v ∈ D := by
    rw [← inv_rat_smul_rat_smul (K := K) hq v, ← heq]; exact D.smul_mem _ hw
  have hL (m : ℤ) : L K s m ∈ D := by
    by_cases hm : m = 0
    · subst hm; exact hgen (by norm_num : (2 : ℚ) ≠ 0) (hbr (L K s 1) (L K s (-1)))
        (by rw [bracket_L_L]; simp [map_ofNat, two_smul])
    · exact hgen (Int.cast_ne_zero.mpr hm) (hbr (L K s m) (L K s 0))
        (by rw [bracket_L_L]; simp [hm, ← Int.cast_smul_eq_zsmul K])
  have hC : C K s ∈ D := hgen (by norm_num : (1 / 2 : ℚ) ≠ 0)
    (sub_mem (hbr (L K s 2) (L K s (-2))) (zsmul_mem (hL 0) 4))
    (by rw [bracket_L_L]; simp [Virasoro.centralCoeff_two])
  have hG (i : ℤ) : G K s i ∈ D := by
    by_cases hi : s.oddIndex i = 0
    · refine hgen (by norm_num : (3 / 2 : ℚ) ≠ 0) (hbr (L K s 1) (G K s (i - 1))) ?_
      rw [bracket_L_G, show (1 : ℤ) + (i - 1) = i by omega]; congr 2
      rw [Sector.oddIndex_def] at hi ⊢; push_cast; linarith
    · exact hgen (neg_ne_zero.mpr hi) (hbr (L K s 0) (G K s i)) (by rw [bracket_L_G]; simp)
  rw [eq_sum x, Finsupp.sum, Finsupp.sum]; exact add_mem
    (add_mem (sum_mem fun m _ ↦ D.smul_mem _ (hL m)) (D.smul_mem _ hC))
    (sum_mem fun i _ ↦ D.smul_mem _ (hG i))
end CenterAndPerfect

/-! #### The `osp(1|2)` Zero-Mode Subsuperalgebra in the Neveu--Schwarz Sector -/
section OspOneTwo
variable (K : Type*) [CommRing K]
/-- The `(3|2)` zero-mode submodule `osp(1|2)` spanned by `{L_{-1}, L_0, L_1, G_{-1}, G_0}`. -/
noncomputable def ospOneTwoSubmodule : Submodule K (SuperVirasoro K .neveuSchwarz) :=
  Submodule.span K {L K .neveuSchwarz (-1), L K .neveuSchwarz 0, L K .neveuSchwarz 1,
    G K .neveuSchwarz (-1), G K .neveuSchwarz 0}

theorem ospOneTwoSubmodule_def : ospOneTwoSubmodule K =
    Submodule.span K {L K .neveuSchwarz (-1), L K .neveuSchwarz 0, L K .neveuSchwarz 1,
      G K .neveuSchwarz (-1), G K .neveuSchwarz 0} := by rfl

/-- `ospOneTwoSubmodule K` is a `ZMod 2`-graded submodule of `SuperVirasoro K .neveuSchwarz`. -/
theorem isGradedSubmodule_ospOneTwoSubmodule :
    IsGradedSubmodule (grading K .neveuSchwarz) (ospOneTwoSubmodule K) := by
  have hp {j} {y} (hyS : y ∈ ospOneTwoSubmodule K) (hyj : y ∈ grading K .neveuSchwarz j) (i) :
      proj (grading K .neveuSchwarz) i y ∈ ospOneTwoSubmodule K := by
    by_cases h : j = i
    · subst h; rwa [proj_of_mem_same _ hyj]
    · rw [proj_of_mem_ne _ hyj h]; exact zero_mem _
  intro i x hx; induction hx using Submodule.span_induction with
  | mem y hy =>
    have hyS : y ∈ ospOneTwoSubmodule K := Submodule.subset_span hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | exact hp hyS (L_mem_grading_zero _) i | exact hp hyS (G_mem_grading_one _) i
  | zero => simp | add _ _ _ _ a b => simpa using add_mem a b
  | smul r _ _ a => simpa using Submodule.smul_mem _ r a
end OspOneTwo
section OspOneTwoBracket
variable (K : Type*) [CommRing K] [Algebra ℚ K]
/-- The `sl₂` even bracket relations inside `osp(1|2)`. -/
theorem ospOneTwo_sl2_relations :
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 1) (L K .neveuSchwarz (-1)) =
      (2 : ℤ) • L K .neveuSchwarz 0 ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 0) (L K .neveuSchwarz 1) =
      (-1 : ℤ) • L K .neveuSchwarz 1 ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 0) (L K .neveuSchwarz (-1)) =
      (1 : ℤ) • L K .neveuSchwarz (-1) :=
  ⟨by simp [Virasoro.centralCoeff_one], by simp, by simp⟩

/-- The even-odd `osp(1|2)` bracket relations in the Neveu--Schwarz sector. -/
theorem ospOneTwo_even_odd_relations :
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 0) (G K .neveuSchwarz (-1)) =
      algebraMap ℚ K (1 / 2) • G K .neveuSchwarz (-1) ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 0) (G K .neveuSchwarz 0) =
      algebraMap ℚ K (-(1 / 2)) • G K .neveuSchwarz 0 ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 1) (G K .neveuSchwarz (-1)) =
      G K .neveuSchwarz 0 ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz (-1)) (G K .neveuSchwarz 0) =
      -G K .neveuSchwarz (-1) ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz 1) (G K .neveuSchwarz 0) = 0 ∧
    bracket (grading K .neveuSchwarz) (L K .neveuSchwarz (-1)) (G K .neveuSchwarz (-1)) = 0 := by
  simp only [bracket_L_G, Sector.oddIndex_neveuSchwarz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem bracket_G_zero_G_neg_one_neveuSchwarz :
    bracket (grading K .neveuSchwarz) (G K .neveuSchwarz 0) (G K .neveuSchwarz (-1)) =
      (2 : K) • L K .neveuSchwarz 0 := by simp

theorem bracket_G_zero_G_zero_neveuSchwarz :
    bracket (grading K .neveuSchwarz) (G K .neveuSchwarz 0) (G K .neveuSchwarz 0) =
      (2 : K) • L K .neveuSchwarz 1 := by simp

theorem bracket_G_neg_one_G_neg_one_neveuSchwarz :
    bracket (grading K .neveuSchwarz) (G K .neveuSchwarz (-1)) (G K .neveuSchwarz (-1)) =
      (2 : K) • L K .neveuSchwarz (-1) := by simp

private lemma span_closed_of_generators {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] M →ₗ[R] M) {S : Set M} (hS : ∀ u ∈ S, ∀ v ∈ S, φ u v ∈ Submodule.span R S)
    {x y : M} (hx : x ∈ Submodule.span R S) (hy : y ∈ Submodule.span R S) :
    φ x y ∈ Submodule.span R S := by
  induction hx using Submodule.span_induction generalizing y with
  | mem u hu => induction hy using Submodule.span_induction with
    | mem v hv => exact hS u hu v hv | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul r _ _ a => simpa using Submodule.smul_mem _ r a
  | zero => simp | add _ _ _ _ a b => simpa using add_mem (a hy) (b hy)
  | smul r _ _ a => simpa using Submodule.smul_mem _ r (a hy)

/-- `ospOneTwoSubmodule K` is closed under the Neveu--Schwarz superbracket. -/
theorem bracket_mem_ospOneTwoSubmodule :
    ∀ x ∈ ospOneTwoSubmodule K, ∀ y ∈ ospOneTwoSubmodule K,
      bracket (grading K .neveuSchwarz) x y ∈ ospOneTwoSubmodule K := by
  refine fun _ hx _ hy ↦ span_closed_of_generators _ (fun u hu v hv ↦ ?_) hx hy
  set S := ospOneTwoSubmodule K
  have hL {m : ℤ} (hm : m ∈ ({-1, 0, 1} : Set ℤ)) : L K .neveuSchwarz m ∈ S := by
    rcases hm with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hG {n : ℤ} (hn : n ∈ ({-1, 0} : Set ℤ)) : G K .neveuSchwarz n ∈ S := by
    rcases hn with rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hLG {m n : ℤ} (hm : m ∈ ({-1, 0, 1} : Set ℤ)) (hn : n ∈ ({-1, 0} : Set ℤ)) :
      bracket (grading K .neveuSchwarz) (L K .neveuSchwarz m) (G K .neveuSchwarz n) ∈ S := by
    rw [bracket_L_G, Sector.oddIndex_neveuSchwarz]
    by_cases h0 : (m : ℚ) / 2 - ((n : ℚ) + 1 / 2) = 0
    · rw [h0, map_zero, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ (hG ?_); rcases hm with rfl | rfl | rfl <;>
        rcases hn with rfl | rfl <;> first | (simp; done) | (exfalso; norm_num at h0)
  have hgen {x} (hx' : x ∈ ({L K .neveuSchwarz (-1), L K .neveuSchwarz 0, L K .neveuSchwarz 1,
      G K .neveuSchwarz (-1), G K .neveuSchwarz 0} : Set _)) :
      (∃ m ∈ ({-1, 0, 1} : Set ℤ), x = L K .neveuSchwarz m) ∨
      (∃ n ∈ ({-1, 0} : Set ℤ), x = G K .neveuSchwarz n) := by
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hgen hu with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;>
    rcases hgen hv with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
  · have hc : Virasoro.centralCoeff m = 0 := by rcases hm with rfl | rfl | rfl <;> simp
    rw [bracket_L_L, hc, map_zero, zero_smul, ite_self, add_zero]; by_cases hmn : m = n
    · subst hmn; simp
    · refine zsmul_mem (hL ?_) _; rcases hm with rfl | rfl | rfl <;>
        rcases hn with rfl | rfl | rfl <;> simp_all
  · exact hLG hm hn
  · rw [bracket_skew_of_mem_zero_right _ _ (L_mem_grading_zero _)]; exact neg_mem (hLG hn hm)
  · rw [bracket_G_G]
    have hcoeff : oddCentralCoeff Sector.neveuSchwarz m = 0 := by
      rcases hm with rfl | rfl <;> simp
    rw [hcoeff, map_zero, zero_smul, ite_self, add_zero, Sector.twiceShift_neveuSchwarz]
    refine Submodule.smul_mem _ _ (hL ?_)
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp

/-- Direct-sum decomposition of the graded `osp(1|2)` submodule. -/
noncomputable instance instDecompositionOspOneTwo : DirectSum.Decomposition
    (subGrading (grading K .neveuSchwarz) (ospOneTwoSubmodule K)) :=
  decompositionSubGrading _ (isGradedSubmodule_ospOneTwoSubmodule K)

/-- The `5`-dimensional Lie superalgebra `osp(1|2)` inside `SuperVirasoro K .neveuSchwarz`. -/
noncomputable instance instLieSuperalgebraOspOneTwo : LieSuperalgebra K
    (subGrading (grading K .neveuSchwarz) (ospOneTwoSubmodule K)) :=
  subalgebra _ (isGradedSubmodule_ospOneTwoSubmodule K) (bracket_mem_ospOneTwoSubmodule K)
end OspOneTwoBracket
end SuperVirasoro

/-! ### 4. Centerless Super Virasoro Algebra and Canonical Quotient Map -/
/-- The centerless `N = 1` super Virasoro (super-Witt) Lie superalgebra over `K` in sector `s`. -/
@[ext]
structure CenterlessSuperVirasoro (K : Type*) [CommRing K] (s : SuperVirasoro.Sector) where
  /-- Even (bosonic) mode coefficients indexed by `m : ℤ`. -/
  even : ℤ →₀ K
  /-- Odd (fermionic) mode coefficients indexed by `i : ℤ`. -/
  odd : ℤ →₀ K

namespace CenterlessSuperVirasoro
section LinearStructure
variable {K : Type*} [CommRing K] {s : SuperVirasoro.Sector}
/-- Componentwise additive commutative group structure on `CenterlessSuperVirasoro K s`. -/
noncomputable instance instAddCommGroup : AddCommGroup (CenterlessSuperVirasoro K s) where
  zero := ⟨0, 0⟩; add x y := ⟨x.even + y.even, x.odd + y.odd⟩
  neg x := ⟨-x.even, -x.odd⟩; sub x y := ⟨x.even - y.even, x.odd - y.odd⟩
  nsmul n x := ⟨n • x.even, n • x.odd⟩; zsmul z x := ⟨z • x.even, z • x.odd⟩
  add_assoc _ _ _ := CenterlessSuperVirasoro.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CenterlessSuperVirasoro.ext (zero_add _) (zero_add _)
  add_zero _ := CenterlessSuperVirasoro.ext (add_zero _) (add_zero _)
  nsmul_zero _ := CenterlessSuperVirasoro.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := CenterlessSuperVirasoro.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := CenterlessSuperVirasoro.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := by apply CenterlessSuperVirasoro.ext <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' _ _ := by apply CenterlessSuperVirasoro.ext <;> apply SubNegMonoid.zsmul_neg'
  neg_add_cancel _ := CenterlessSuperVirasoro.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CenterlessSuperVirasoro.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := CenterlessSuperVirasoro.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `CenterlessSuperVirasoro K s`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (CenterlessSuperVirasoro K s) := ⟨0⟩

/-- Componentwise `K`-module structure on `CenterlessSuperVirasoro K s`. -/
noncomputable instance instModule : Module K (CenterlessSuperVirasoro K s) where
  smul r x := ⟨r • x.even, r • x.odd⟩
  one_smul _ := CenterlessSuperVirasoro.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := CenterlessSuperVirasoro.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := CenterlessSuperVirasoro.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := CenterlessSuperVirasoro.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := CenterlessSuperVirasoro.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := CenterlessSuperVirasoro.ext (zero_smul _ _) (zero_smul _ _)

section Accessors
variable (x y : CenterlessSuperVirasoro K s) (r : K)
@[simp, grind =] theorem zero_even : (0 : CenterlessSuperVirasoro K s).even = 0 := by rfl

@[simp, grind =] theorem zero_odd : (0 : CenterlessSuperVirasoro K s).odd = 0 := by rfl

@[simp, grind =] theorem add_even : (x + y).even = x.even + y.even := by rfl

@[simp, grind =] theorem add_odd : (x + y).odd = x.odd + y.odd := by rfl

@[simp, grind =] theorem neg_even : (-x).even = -x.even := by rfl

@[simp, grind =] theorem neg_odd : (-x).odd = -x.odd := by rfl

@[simp, grind =] theorem sub_even : (x - y).even = x.even - y.even := by rfl

@[simp, grind =] theorem sub_odd : (x - y).odd = x.odd - y.odd := by rfl

@[simp, grind =] theorem smul_even : (r • x).even = r • x.even := by rfl

@[simp, grind =] theorem smul_odd : (r • x).odd = r • x.odd := by rfl
end Accessors

variable (K s)
/-- The `m`-th bosonic generator `L_m` (`m ∈ ℤ`) of `CenterlessSuperVirasoro K s`. -/
noncomputable def L (m : ℤ) : CenterlessSuperVirasoro K s := ⟨Finsupp.single m 1, 0⟩

theorem L_def (m : ℤ) : L K s m = ⟨Finsupp.single m 1, 0⟩ := by rfl

@[simp, grind =] theorem L_even (m : ℤ) : (L K s m).even = Finsupp.single m 1 := by rfl

@[simp, grind =] theorem L_odd (m : ℤ) : (L K s m).odd = 0 := by rfl

/-- The `i`-th fermionic generator `G_{i + s.shift}` of `CenterlessSuperVirasoro K s`. -/
noncomputable def G (i : ℤ) : CenterlessSuperVirasoro K s := ⟨0, Finsupp.single i 1⟩

theorem G_def (i : ℤ) : G K s i = ⟨0, Finsupp.single i 1⟩ := by rfl

@[simp, grind =] theorem G_even (i : ℤ) : (G K s i).even = 0 := by rfl

@[simp, grind =] theorem G_odd (i : ℤ) : (G K s i).odd = Finsupp.single i 1 := by rfl

/-- `CenterlessSuperVirasoro K s` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (CenterlessSuperVirasoro K s) :=
  ⟨⟨L K s 0, 0, fun h ↦ one_ne_zero (α := K) <| by
    simpa [L_even, zero_even] using congrArg (fun x : CenterlessSuperVirasoro K s ↦ x.even 0) h⟩⟩

/-- Canonical `K`-linear equivalence `CenterlessSuperVirasoro K s ≃ₗ[K] (ℤ →₀ K) × (ℤ →₀ K)`. -/
def toProdLinearEquiv : CenterlessSuperVirasoro K s ≃ₗ[K] ((ℤ →₀ K) × (ℤ →₀ K)) where
  toFun x := (x.even, x.odd); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : CenterlessSuperVirasoro K s) :
    toProdLinearEquiv K s x = (x.even, x.odd) := by rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : (ℤ →₀ K) × (ℤ →₀ K)) :
    (toProdLinearEquiv K s).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Canonical `K`-basis of `CenterlessSuperVirasoro K s` indexed by `ℤ ⊕ ℤ`. -/
noncomputable def basis : Module.Basis (ℤ ⊕ ℤ) K (CenterlessSuperVirasoro K s) :=
  ((Finsupp.basisSingleOne (R := K) (ι := ℤ)).prod
    (Finsupp.basisSingleOne (R := K) (ι := ℤ))).map (toProdLinearEquiv K s).symm

@[simp, grind =] theorem basis_inl (m : ℤ) :
    basis K s (Sum.inl m) = L K s m := by simp [basis, L_def]

@[simp, grind =] theorem basis_inr (i : ℤ) :
    basis K s (Sum.inr i) = G K s i := by simp [basis, G_def]

@[simp, grind =] theorem basis_repr_inl (x : CenterlessSuperVirasoro K s) (m : ℤ) :
    (basis K s).repr x (Sum.inl m) = x.even m := by simp [basis]

@[simp, grind =] theorem basis_repr_inr (x : CenterlessSuperVirasoro K s) (i : ℤ) :
    (basis K s).repr x (Sum.inr i) = x.odd i := by simp [basis]

/-- `CenterlessSuperVirasoro K s` is a free `K`-module. -/
instance instModuleFree : Module.Free K (CenterlessSuperVirasoro K s) :=
  Module.Free.of_basis (basis K s)
variable {K s}
/-- Two `K`-linear maps out of `CenterlessSuperVirasoro K s` agree if they agree on `L`, `G`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : CenterlessSuperVirasoro K s →ₗ[K] M} (hL : ∀ m : ℤ, f (L K s m) = g (L K s m))
    (hG : ∀ i : ℤ, f (G K s i) = g (G K s i)) : f = g := by
  apply (basis K s).ext; rintro (m | i) <;> simp [hL, hG]
end LinearStructure

section Grading
variable (K : Type*) [CommRing K] (s : SuperVirasoro.Sector)
/-- The canonical `ZMod 2`-grading on `CenterlessSuperVirasoro K s`. -/
noncomputable def grading : ZMod 2 → Submodule K (CenterlessSuperVirasoro K s) :=
  comapGrading (prodGrading K (ℤ →₀ K) (ℤ →₀ K)) (toProdLinearEquiv K s)

theorem grading_def (i : ZMod 2) : grading K s i =
    comapGrading (prodGrading K (ℤ →₀ K) (ℤ →₀ K)) (toProdLinearEquiv K s) i := by rfl

/-- Internal direct-sum decomposition of `CenterlessSuperVirasoro K s`. -/
noncomputable instance instDecompositionGrading : DirectSum.Decomposition (grading K s) :=
  (funext (grading_def K s)).symm ▸
    instDecompositionComapGrading (prodGrading K (ℤ →₀ K) (ℤ →₀ K)) (toProdLinearEquiv K s)
variable {K s}
@[simp, grind =] theorem mem_grading_zero_iff {x : CenterlessSuperVirasoro K s} :
    x ∈ grading K s 0 ↔ x.odd = 0 := by
  rw [grading_def, mem_comapGrading_iff, mem_prodGrading_zero_iff]; rfl

@[simp, grind =] theorem mem_grading_one_iff {x : CenterlessSuperVirasoro K s} :
    x ∈ grading K s 1 ↔ x.even = 0 := by
  rw [grading_def, mem_comapGrading_iff, mem_prodGrading_one_iff]; rfl

theorem L_mem_grading_zero (m : ℤ) : L K s m ∈ grading K s 0 := by simp

theorem G_mem_grading_one (i : ℤ) : G K s i ∈ grading K s 1 := by simp
end Grading
end CenterlessSuperVirasoro

namespace SuperVirasoro
variable (K : Type*) [CommRing K] (s : Sector)
/-- Canonical central quotient map `SuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s`. -/
noncomputable def toCenterless : SuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s where
  toFun x := ⟨-x.even.mode, x.odd⟩
  map_add' _ _ := CenterlessSuperVirasoro.ext (by simp; abel) (by simp)
  map_smul' _ _ := CenterlessSuperVirasoro.ext (by simp) (by simp)

theorem toCenterless_def : toCenterless K s =
    ⟨⟨fun x ↦ ⟨-x.even.mode, x.odd⟩, fun _ _ ↦ CenterlessSuperVirasoro.ext (by simp; abel)
      (by simp)⟩, fun _ _ ↦ CenterlessSuperVirasoro.ext (by simp) (by simp)⟩ := by rfl

@[grind =] theorem toCenterless_apply (x : SuperVirasoro K s) :
    toCenterless K s x = ⟨-x.even.mode, x.odd⟩ := by rfl

@[simp, grind =] theorem toCenterless_even (x : SuperVirasoro K s) :
    (toCenterless K s x).even = -x.even.mode := by rfl

@[simp, grind =] theorem toCenterless_odd (x : SuperVirasoro K s) :
    (toCenterless K s x).odd = x.odd := by rfl

@[simp, grind =] theorem toCenterless_L (m : ℤ) :
    toCenterless K s (L K s m) = CenterlessSuperVirasoro.L K s m := by ext <;> simp

@[simp, grind =] theorem toCenterless_C : toCenterless K s (C K s) = 0 := by ext <;> simp

@[simp, grind =] theorem toCenterless_G (i : ℤ) :
    toCenterless K s (G K s i) = CenterlessSuperVirasoro.G K s i := by ext <;> simp

/-- `toCenterless` is surjective. -/
theorem toCenterless_surjective : Function.Surjective (toCenterless K s) := fun y ↦
  ⟨⟨⟨-y.even, 0⟩, y.odd⟩, by ext <;> simp⟩
variable {K s}
/-- `toCenterless` preserves the `ZMod 2`-grading. -/
theorem toCenterless_mem_grading {i : ZMod 2} {x : SuperVirasoro K s} (hx : x ∈ grading K s i) :
    toCenterless K s x ∈ CenterlessSuperVirasoro.grading K s i := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> [simpa using hx; simp [mem_grading_one_iff.mp hx]]
end SuperVirasoro

namespace CenterlessSuperVirasoro
variable (K : Type*) [CommRing K] (s : SuperVirasoro.Sector)
private noncomputable def sectionLift : CenterlessSuperVirasoro K s →ₗ[K] SuperVirasoro K s where
  toFun y := ⟨⟨-y.even, 0⟩, y.odd⟩
  map_add' _ _ := SuperVirasoro.ext (Virasoro.ext (by simp; abel) (by simp)) (by simp)
  map_smul' _ _ := SuperVirasoro.ext (Virasoro.ext (by simp) (by simp)) (by simp)
variable {K s}
private lemma sectionLift_apply (y : CenterlessSuperVirasoro K s) :
    sectionLift K s y = ⟨⟨-y.even, 0⟩, y.odd⟩ := rfl

private lemma sectionLift_mem_grading {i : ZMod 2} {y : CenterlessSuperVirasoro K s}
    (hy : y ∈ grading K s i) : sectionLift K s y ∈ SuperVirasoro.grading K s i := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> [simpa [sectionLift] using hy;
    simp [sectionLift, Virasoro.ext_iff, mem_grading_one_iff.mp hy]]

private lemma sectionLift_toCenterless (x : SuperVirasoro K s) : sectionLift K s
    (SuperVirasoro.toCenterless K s x) = x + (-x.even.central) • SuperVirasoro.C K s := by
  simp [sectionLift, SuperVirasoro.ext_iff, Virasoro.ext_iff]

private lemma toCenterless_sectionLift (y : CenterlessSuperVirasoro K s) :
    SuperVirasoro.toCenterless K s (sectionLift K s y) = y := by
  simp [sectionLift, CenterlessSuperVirasoro.ext_iff]

private lemma sectionLift_L (m : ℤ) : sectionLift K s (L K s m) = SuperVirasoro.L K s m := by
  simp [sectionLift, SuperVirasoro.ext_iff, Virasoro.ext_iff]

private lemma sectionLift_G (i : ℤ) : sectionLift K s (G K s i) = SuperVirasoro.G K s i := by
  simp [sectionLift, SuperVirasoro.ext_iff, Virasoro.ext_iff]
variable (K s) [Algebra ℚ K]
/-- The Lie superalgebra structure on `CenterlessSuperVirasoro K s` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieSuperalgebra : LieSuperalgebra K (grading K s) where
  bracket := LinearMap.mk₂ K
    (fun u v ↦ SuperVirasoro.toCenterless K s
      (bracket (SuperVirasoro.grading K s) ⟨⟨-u.even, 0⟩, u.odd⟩ ⟨⟨-v.even, 0⟩, v.odd⟩))
    (fun _ _ _ ↦ by simp only [← sectionLift_apply, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [← sectionLift_apply, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [← sectionLift_apply, map_add])
    (fun _ _ _ ↦ by simp only [← sectionLift_apply, map_smul])
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ by
    exact SuperVirasoro.toCenterless_mem_grading
      (bracket_mem_grading (sectionLift_mem_grading hx) (sectionLift_mem_grading hy))
  bracket_skew := fun {i j _ _} hx hy ↦ by
    simp only [LinearMap.mk₂_apply, ← sectionLift_apply]
    rw [bracket_skew (sectionLift_mem_grading hx) (sectionLift_mem_grading hy), map_neg]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]
  bracket_jacobi := fun {i j _ _} z hx hy ↦ by
    simp only [LinearMap.mk₂_apply, ← sectionLift_apply, sectionLift_toCenterless, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, SuperVirasoro.bracket_C_left,
      SuperVirasoro.bracket_C_right, smul_zero, add_zero]
    rw [bracket_jacobi (sectionLift K s z) (sectionLift_mem_grading hx)
      (sectionLift_mem_grading hy), map_add]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma bracket_mk (u v : CenterlessSuperVirasoro K s) :
    bracket (grading K s) u v = SuperVirasoro.toCenterless K s
      (bracket (SuperVirasoro.grading K s) (sectionLift K s u) (sectionLift K s v)) := by
  rw [sectionLift_apply, sectionLift_apply]; exact LinearMap.mk₂_apply K _ u v

@[simp, grind =] theorem bracket_L_L (m n : ℤ) :
    bracket (grading K s) (L K s m) (L K s n) = (m - n) • L K s (m + n) := by
  rw [bracket_mk, sectionLift_L, sectionLift_L, SuperVirasoro.bracket_L_L, map_add, map_zsmul,
    SuperVirasoro.toCenterless_L]; split_ifs <;> simp

@[simp, grind =] theorem bracket_L_G (m i : ℤ) : bracket (grading K s) (L K s m) (G K s i) =
    algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i) := by
  rw [bracket_mk, sectionLift_L, sectionLift_G, SuperVirasoro.bracket_L_G]; simp

@[simp, grind =] theorem bracket_G_L (i m : ℤ) : bracket (grading K s) (G K s i) (L K s m) =
    -algebraMap ℚ K ((m : ℚ) / 2 - s.oddIndex i) • G K s (m + i) := by
  rw [bracket_mk, sectionLift_G, sectionLift_L, SuperVirasoro.bracket_G_L]; simp

@[simp, grind =] theorem bracket_G_G (i j : ℤ) :
    bracket (grading K s) (G K s i) (G K s j) = (2 : K) • L K s (i + j + s.twiceShift) := by
  rw [bracket_mk, sectionLift_G, sectionLift_G, SuperVirasoro.bracket_G_G, map_add, map_smul,
    SuperVirasoro.toCenterless_L]; split_ifs <;> simp
end CenterlessSuperVirasoro

namespace SuperVirasoro
variable (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector)
/-- `toCenterless` preserves the Lie superbracket. -/
theorem map_bracket (x y : SuperVirasoro K s) : toCenterless K s (bracket (grading K s) x y) =
    bracket (CenterlessSuperVirasoro.grading K s) (toCenterless K s x) (toCenterless K s y) := by
  rw [CenterlessSuperVirasoro.bracket_mk, CenterlessSuperVirasoro.sectionLift_toCenterless,
    CenterlessSuperVirasoro.sectionLift_toCenterless]; simp [bracket_C_left, bracket_C_right]

/-- The kernel of `toCenterless` equals the center of `SuperVirasoro K s`. -/
theorem ker_toCenterless : LinearMap.ker (toCenterless K s) = centerSubmodule (grading K s) := by
  ext x; rw [LinearMap.mem_ker, mem_centerSubmodule_iff]
  simp [toCenterless_apply, CenterlessSuperVirasoro.ext_iff]
end SuperVirasoro

namespace CenterlessSuperVirasoro
variable {K : Type*} [CommRing K] [Algebra ℚ K] {s : SuperVirasoro.Sector}
private lemma even_bracket_L_zero (y : CenterlessSuperVirasoro K s) (m : ℤ) :
    (bracket (grading K s) (L K s 0) y).even m = algebraMap ℚ K (-m) * y.even m :=
  let π : CenterlessSuperVirasoro K s →ₗ[K] K :=
    (Finsupp.lapply m).comp ((LinearMap.fst K _ _).comp (toProdLinearEquiv K s).toLinearMap)
  LinearMap.congr_fun (linearMap_ext (f := π.comp (bracket (grading K s) (L K s 0)))
    (g := algebraMap ℚ K (-m) • π) (fun _ ↦ by
      simp [π, Finsupp.single_apply, eq_comm, ← Int.cast_smul_eq_zsmul K, map_neg, map_intCast]
      split_ifs with h <;> simp [h]) fun _ ↦ by simp [π]) y
variable (K s)
/-- The center of `CenterlessSuperVirasoro K s` is trivial (`⊥`). -/
theorem mem_centerSubmodule_eq_bot : centerSubmodule (grading K s) = ⊥ := by
  rw [eq_bot_iff]; intro y hy; rw [LieSuperalgebra.mem_centerSubmodule_iff] at hy
  have hL0 : bracket (grading K s) (L K s 0) y = 0 := by
    rw [bracket_skew_of_mem_zero_left _ (L_mem_grading_zero 0) y, hy (L K s 0), neg_zero]
  have hodd : y.odd = 0 := SuperVirasoro.odd_eq_zero_of_brackets (x := sectionLift K s y)
    (by have h0 := congrArg (fun v ↦ v.even s.twiceShift) (hy (G K s 0))
        rwa [← toCenterless_sectionLift y, ← SuperVirasoro.toCenterless_G,
          ← SuperVirasoro.map_bracket, zero_even, Finsupp.zero_apply] at h0)
    fun i ↦ by
      have h0 := congrArg (fun v ↦ v.odd i) hL0
      rwa [← toCenterless_sectionLift y, ← SuperVirasoro.toCenterless_L,
        ← SuperVirasoro.map_bracket, zero_odd, Finsupp.zero_apply] at h0
  have hev {m : ℤ} (hm : m ≠ 0) : y.even m = 0 := by
    have hbr := even_bracket_L_zero y m
    rw [hL0, zero_even, Finsupp.zero_apply] at hbr
    exact SuperVirasoro.eq_zero_of_rat_mul (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) hbr.symm
  have hy0 : y = y.even 0 • L K s 0 := CenterlessSuperVirasoro.ext
    (Finsupp.ext fun m ↦ by by_cases hm : m = 0 <;> simp [hm, hev]) (by simp [hodd])
  have hz : y.even 0 = 0 := by
    have h1 : bracket (grading K s) (L K s 1) y = 0 := by
      rw [bracket_skew_of_mem_zero_left _ (L_mem_grading_zero 1) y, hy (L K s 1), neg_zero]
    rw [hy0, map_smul, bracket_L_L] at h1; simpa using congrArg (fun v ↦ v.even 1) h1
  rw [hy0, hz, zero_smul, Submodule.mem_bot]

/-- `CenterlessSuperVirasoro K s` is perfect: its derived submodule equals `⊤`. -/
theorem derivedSubmodule_eq_top : derivedSubmodule (grading K s) = ⊤ := by
  rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := SuperVirasoro.toCenterless_surjective K s y
  have hle : derivedSubmodule (SuperVirasoro.grading K s) ≤
      (derivedSubmodule (grading K s)).comap (SuperVirasoro.toCenterless K s) := by
    rw [derivedSubmodule_le_iff]; intro u v; rw [Submodule.mem_comap, SuperVirasoro.map_bracket]
    exact bracket_mem_derivedSubmodule _ _ _
  exact hle (by rw [SuperVirasoro.derivedSubmodule_eq_top]; trivial)
end CenterlessSuperVirasoro
end LieSuperalgebra
end PaperLib
