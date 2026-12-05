module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The Tits Building of Proper Subspaces and the Steinberg Module of General Linear Groups
Simplicial homology of $T_N(F)$, the Steinberg module $\mathrm{St}_N(F)$, Solomon's dimension
formula, and Borel-Serre duality balance (Borel-Serre 1973, Brown 1982, Solomon 1969).
-/
@[expose] public section
namespace Algebra.KTheory.SteinbergModGln
/-! ### 1. Proper Nonzero Subspace Poset and Dimension Bounds on $T_N(F)$ -/
/-- Canonical finite-dimensionality of `Fin N → F` over a field `F`. -/
scoped instance instFiniteDimensionalVec (F : Type*) [Field F] (N : ℕ) :
    FiniteDimensional F (Fin N → F) := inferInstance

/-- Canonical primality instance `Fact (Nat.Prime 5)` for concrete `ZMod 5` field checks. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- A subspace `W ≤ V` is proper and nonzero (`0 < W < V`) if `W ≠ ⊥` and `W ≠ ⊤`. -/
def IsProperSubspace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) : Prop := W ≠ ⊥ ∧ W ≠ ⊤

/-- Propositional unfolding of `IsProperSubspace`. -/
@[scoped simp] theorem isProperSubspace_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) : IsProperSubspace W ↔ W ≠ ⊥ ∧ W ≠ ⊤ := Iff.rfl

/-- Proper nonzero subspaces satisfy `1 ≤ finrank W`, `finrank W + 1 ≤ finrank V`, `2 ≤ dim V`. -/
theorem properSubspace_finrank_bounds {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {W : Submodule F V} (hW : IsProperSubspace W) :
    1 ≤ Module.finrank F W ∧ Module.finrank F W + 1 ≤ Module.finrank F V ∧
      2 ≤ Module.finrank F V := by
  have hpos : 0 < Module.finrank F W := by
    by_contra hle
    exact hW.1 ((Submodule.finrank_eq_zero).mp (Nat.eq_zero_of_not_pos hle))
  have hlt : Module.finrank F W < Module.finrank F V := Submodule.finrank_lt hW.2
  exact ⟨Nat.succ_le_of_lt hpos, Nat.succ_le_of_lt hlt, by omega⟩

/-- Conversely, `1 ≤ finrank W` and `finrank W + 1 ≤ finrank V` imply `IsProperSubspace W`. -/
theorem isProperSubspace_of_finrank_bounds {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {W : Submodule F V}
    (hlow : 1 ≤ Module.finrank F W) (hhigh : Module.finrank F W + 1 ≤ Module.finrank F V) :
    IsProperSubspace W := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · rw [(Submodule.finrank_eq_zero).mpr hbot] at hlow
    omega
  · rw [htop, finrank_top] at hhigh
    omega

/-- A `k`-simplex of `T_N(F)` is a strictly increasing chain of `k + 1` proper nonzero subspaces. -/
def IsTitsSimplex {F : Type*} [Field F] {N k : ℕ}
    (flag : Fin (k + 1) → Submodule F (Fin N → F)) : Prop :=
  (∀ i : Fin (k + 1), IsProperSubspace (flag i)) ∧ StrictMono flag

/-- Simplicial characterization of `IsTitsSimplex`. -/
@[scoped simp] theorem isTitsSimplex_iff {F : Type*} [Field F] {N k : ℕ}
    (flag : Fin (k + 1) → Submodule F (Fin N → F)) :
    IsTitsSimplex flag ↔ (∀ i : Fin (k + 1), IsProperSubspace (flag i)) ∧ StrictMono flag := Iff.rfl

/-- Type of `k`-simplices of the spherical Tits building `T_N(F)`. -/
def TitsSimplex (F : Type*) [Field F] (N k : ℕ) : Type _ :=
  { flag : Fin (k + 1) → Submodule F (Fin N → F) // IsTitsSimplex flag }

/-- Extensionality for `TitsSimplex`. -/
@[scoped ext] theorem titsSimplex_ext {F : Type*} [Field F] {N k : ℕ} {s₁ s₂ : TitsSimplex F N k}
    (h : ∀ i : Fin (k + 1), s₁.1 i = s₂.1 i) : s₁ = s₂ := Subtype.ext (funext h)

private theorem finrank_flag_step {F : Type*} [Field F] {N k : ℕ} (s : TitsSimplex F N k)
    (i : Fin (k + 1)) : ∀ (m : ℕ) (hm : m < k + 1), i.1 ≤ m →
      Module.finrank F (s.1 i) + m ≤ Module.finrank F (s.1 ⟨m, hm⟩) + i.1
  | 0, hm, hi0 => by rw [(Fin.ext (Nat.eq_zero_of_le_zero hi0) : i = ⟨0, hm⟩)]
  | m + 1, hm, him => by
      by_cases heq : i.1 = m + 1
      · rw [(Fin.ext heq : i = ⟨m + 1, hm⟩)]
      · have hm' : m < k + 1 := Nat.lt_of_succ_lt hm
        have prev := finrank_flag_step s i m hm' (by omega)
        have hstep := Submodule.finrank_lt_finrank_of_lt
          (s.2.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m) : (⟨m, hm'⟩ : Fin (k + 1)) < ⟨m + 1, hm⟩))
        omega

/-- Dimension bounds `i + 1 ≤ finrank (s i)`, `finrank (s (last k)) + 1 ≤ N`, and `k + 2 ≤ N`. -/
theorem titsSimplex_dimension_bounds {F : Type*} [Field F] {N k : ℕ}
    [FiniteDimensional F (Fin N → F)] (s : TitsSimplex F N k) (i : Fin (k + 1)) :
    i.1 + 1 ≤ Module.finrank F (s.1 i) ∧
      Module.finrank F (s.1 (Fin.last k)) + 1 ≤ N ∧ k + 2 ≤ N := by
  have hb0 := properSubspace_finrank_bounds (s.2.1 0)
  have hblast := properSubspace_finrank_bounds (s.2.1 (Fin.last k))
  rw [Module.finrank_fin_fun] at hblast
  have hsi := finrank_flag_step s 0 i.1 i.2 (Nat.zero_le _)
  have hsk := finrank_flag_step s 0 k (Nat.lt_succ_self k) (Nat.zero_le _)
  change Module.finrank F (s.1 0) + i.1 ≤ Module.finrank F (s.1 i) + 0 at hsi
  change Module.finrank F (s.1 0) + k ≤ Module.finrank F (s.1 (Fin.last k)) + 0 at hsk
  exact ⟨by omega, hblast.2.1, by omega⟩

/-- No `k`-simplex exists in `T_N(F)` when `N < k + 2`. -/
theorem titsSimplex_isEmpty_of_lt {F : Type*} [Field F] {N k : ℕ} (hNk : N < k + 2) :
    IsEmpty (TitsSimplex F N k) :=
  ⟨fun s ↦ Nat.not_le_of_lt hNk (titsSimplex_dimension_bounds s 0).2.2⟩

/-- Chamber dimension pinning: when `d + 2 = N`, every chamber `s` has `finrank (s i) = i + 1`. -/
theorem titsSimplex_chamber_finrank_eq {F : Type*} [Field F] {N d : ℕ}
    [FiniteDimensional F (Fin N → F)] (hd : d + 2 = N) (s : TitsSimplex F N d)
    (i : Fin (d + 1)) : Module.finrank F (s.1 i) = i.1 + 1 := by
  have hb := titsSimplex_dimension_bounds s i
  have hgap := finrank_flag_step s i d (Nat.lt_succ_self d) (Fin.le_last i)
  change Module.finrank F (s.1 i) + d ≤ Module.finrank F (s.1 (Fin.last d)) + i.1 at hgap
  omega

/-! ### 2. Projective Line $T_2(F) = \mathbb{P}^1(F)$, Modular Symbols, and $\mathrm{St}_2(F)$ -/

/-- Augmentation map `ε : ℤ[ℙ¹(F)] →ₗ[ℤ] ℤ` summing formal cusp coefficients. -/
noncomputable def projAugmentation (F : Type*) [Field F] :
    (Projectivization F (Fin 2 → F) →₀ ℤ) →ₗ[ℤ] ℤ where
  toFun z := z.sum (fun _ c ↦ c)
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' _ _ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.mul_sum]
    rfl

/-- Evaluation of `projAugmentation` on `Finsupp.single p c`. -/
@[scoped simp] theorem projAugmentation_single {F : Type*} [Field F]
    (p : Projectivization F (Fin 2 → F)) (c : ℤ) : projAugmentation F (Finsupp.single p c) = c := by
  change (Finsupp.single p c).sum (fun _ n ↦ n) = c
  exact Finsupp.sum_single_index rfl

/-- Rank-two Steinberg module `St_2(F) = ker(ε : ℤ[ℙ¹(F)] → ℤ)`. -/
noncomputable def steinbergModTwo (F : Type*) [Field F] :
    Submodule ℤ (Projectivization F (Fin 2 → F) →₀ ℤ) := LinearMap.ker (projAugmentation F)

/-- Membership in `steinbergModTwo F` holds iff `projAugmentation F z = 0`. -/
@[scoped simp] theorem mem_steinbergModTwo_iff {F : Type*} [Field F]
    (z : Projectivization F (Fin 2 → F) →₀ ℤ) :
    z ∈ steinbergModTwo F ↔ projAugmentation F z = 0 := LinearMap.mem_ker

/-- Standard origin cusp `[1 : 0] ∈ ℙ¹(F)`. -/
def originCuspTwo (F : Type*) [Field F] : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ![(1 : F), 0] (fun h ↦ one_ne_zero (congrFun h 0))

/-- Standard infinity cusp `[0 : 1] ∈ ℙ¹(F)`. -/
def infinityCuspTwo (F : Type*) [Field F] : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ![(0 : F), 1] (fun h ↦ one_ne_zero (congrFun h 1))

/-- Distinctness `[1 : 0] ≠ [0 : 1]` in `ℙ¹(F)`. -/
theorem originCuspTwo_ne_infinityCuspTwo (F : Type*) [Field F] :
    originCuspTwo F ≠ infinityCuspTwo F := by
  intro h
  rw [originCuspTwo, infinityCuspTwo, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨a, ha⟩
  have h0 := congrFun ha 0
  simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero] at h0
  exact one_ne_zero h0.symm

/-- Exactness and splitting of `0 → St_2(F) → ℤ[ℙ¹(F)] → ε → ℤ → 0`. -/
theorem steinbergModTwo_augmentation_exact (F : Type*) [Field F] :
    LinearMap.ker (projAugmentation F) = steinbergModTwo F ∧
      Function.Surjective (projAugmentation F) ∧
      (projAugmentation F).comp (Finsupp.lsingle (originCuspTwo F)) = LinearMap.id := by
  refine ⟨rfl, fun c ↦ ⟨Finsupp.single (originCuspTwo F) c, projAugmentation_single _ c⟩, ?_⟩
  ext1
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
    projAugmentation_single]

/-- Modular symbol `{α, β} = [β] - [α] ∈ ℤ[ℙ¹(F)]`. -/
noncomputable def modularSymbolTwo {F : Type*} [Field F]
    (α β : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) →₀ ℤ :=
  Finsupp.single β 1 - Finsupp.single α 1

/-- Modular symbol cocycle laws and Manin-Chasles 3-term identity `{α, β} + {β, γ} = {α, γ}`. -/
theorem modularSymbolTwo_cocycle_laws {F : Type*} [Field F]
    (α β γ : Projectivization F (Fin 2 → F)) :
    modularSymbolTwo α β ∈ steinbergModTwo F ∧ modularSymbolTwo α α = 0 ∧
      modularSymbolTwo β α = -modularSymbolTwo α β ∧
      modularSymbolTwo α β + modularSymbolTwo β γ = modularSymbolTwo α γ := by
  refine ⟨?_, sub_self _, by simp only [modularSymbolTwo, neg_sub], ?_⟩
  · rw [mem_steinbergModTwo_iff, modularSymbolTwo, map_sub,
      projAugmentation_single, projAugmentation_single, sub_self]
  · simp only [modularSymbolTwo]
    abel

/-- `steinbergModTwo F` is generated over `ℤ` by modular symbols `{[1 : 0], β}`. -/
theorem steinbergModTwo_eq_span_modularSymbols (F : Type*) [Field F] :
    steinbergModTwo F = Submodule.span ℤ (Set.range (fun β : Projectivization F (Fin 2 → F) ↦
      modularSymbolTwo (originCuspTwo F) β)) := by
  apply le_antisymm
  · intro z hz
    have hsum : ∑ x ∈ z.support, z x • Finsupp.single x (1 : ℤ) = z := by
      conv_rhs => rw [← z.sum_single]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    have haug : ∑ x ∈ z.support, z x = 0 := (mem_steinbergModTwo_iff z).mp hz
    have hdec : z = ∑ x ∈ z.support, z x • modularSymbolTwo (originCuspTwo F) x := by
      simp only [modularSymbolTwo, smul_sub, Finset.sum_sub_distrib, hsum]
      rw [← Finset.sum_smul, haug, zero_smul, sub_zero]
    exact hdec ▸ Submodule.sum_mem _ (fun x _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x, rfl⟩))
  · rw [Submodule.span_le]
    rintro w ⟨β, rfl⟩
    exact (modularSymbolTwo_cocycle_laws (originCuspTwo F) β β).1

/-- Projective action of `GL_2(F)` on `ℙ¹(F)`. -/
def glTwoProjAct {F : Type*} [Field F] (g : GL (Fin 2) F) :
    Projectivization F (Fin 2 → F) → Projectivization F (Fin 2 → F) :=
  Projectivization.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap
    (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective

/-- Induced `ℤ`-linear action of `GL_2(F)` on `ℤ[ℙ¹(F)]`. -/
noncomputable def glTwoChainHom {F : Type*} [Field F] (g : GL (Fin 2) F) :
    (Projectivization F (Fin 2 → F) →₀ ℤ) →ₗ[ℤ] (Projectivization F (Fin 2 → F) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (glTwoProjAct g)

/-- `GL_2(F)`-equivariance of augmentation, `steinbergModTwo F`, and modular symbols. -/
theorem glTwoChainHom_equivariance {F : Type*} [Field F] (g : GL (Fin 2) F)
    (α β : Projectivization F (Fin 2 → F)) (z : Projectivization F (Fin 2 → F) →₀ ℤ) :
    projAugmentation F (glTwoChainHom g z) = projAugmentation F z ∧
      (z ∈ steinbergModTwo F → glTwoChainHom g z ∈ steinbergModTwo F) ∧
      glTwoChainHom g (modularSymbolTwo α β) =
        modularSymbolTwo (glTwoProjAct g α) (glTwoProjAct g β) := by
  have haug : projAugmentation F (glTwoChainHom g z) = projAugmentation F z := by
    change (Finsupp.mapDomain (glTwoProjAct g) z).sum (fun _ c ↦ c) = z.sum (fun _ c ↦ c)
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine ⟨haug, fun hz ↦ ?_, ?_⟩
  · rw [mem_steinbergModTwo_iff] at hz ⊢
    rw [haug, hz]
  · simp only [modularSymbolTwo, map_sub, glTwoChainHom, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]

/-! ### 3. Simplicial Boundary Complex, Reduced $H_0$ Acyclicity, and General $\mathrm{St}_N(F)$ -/

/-- `i`-th simplicial face `d_i(s) : TitsSimplex F N k` omitting vertex `i` via `i.succAbove`. -/
def faceTitsSimplex {F : Type*} [Field F] {N k : ℕ} (i : Fin (k + 2))
    (s : TitsSimplex F N (k + 1)) : TitsSimplex F N k :=
  ⟨fun j ↦ s.1 (i.succAbove j), ⟨fun j ↦ s.2.1 (i.succAbove j),
    s.2.2.comp (Fin.strictMono_succAbove i)⟩⟩

/-- Simplicial face commutation law `d_i (d_{j+1} s) = d_j (d_i s)` for `i ≤ j`. -/
theorem faceTitsSimplex_comp_succAbove {F : Type*} [Field F] {N k : ℕ}
    {i j : Fin (k + 2)} (hij : i ≤ j) (s : TitsSimplex F N (k + 2)) :
    faceTitsSimplex i (faceTitsSimplex j.succ s) =
      faceTitsSimplex j (faceTitsSimplex i.castSucc s) := by
  refine titsSimplex_ext (fun m ↦ congrArg s.1 (Fin.ext ?_))
  have hij_v : i.1 ≤ j.1 := hij
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  by_cases hmi : m.1 < i.1
  · have hmj : m.1 < j.1 := lt_of_lt_of_le hmi hij_v
    have h1 : m.1 < j.1 + 1 := by omega
    simp only [hmi, hmj, h1, ↓reduceIte, Fin.val_castSucc]
  · by_cases hmj : m.1 < j.1
    · have h1 : m.1 + 1 < j.1 + 1 := by omega
      simp only [hmi, hmj, h1, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
    · have h1 : ¬ m.1 + 1 < j.1 + 1 := by omega
      have h2 : ¬ m.1 + 1 < i.1 := by omega
      simp only [hmi, hmj, h1, h2, ↓reduceIte, Fin.val_succ]

/-- Simplicial boundary `∂_{k+1}([s]) = ∑_{i : Fin (k+2)} (-1)^i [d_i s]` on a single simplex. -/
noncomputable def simplexBoundaryChain {F : Type*} [Field F] {N k : ℕ}
    (s : TitsSimplex F N (k + 1)) : TitsSimplex F N k →₀ ℤ :=
  ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • Finsupp.single (faceTitsSimplex i s) 1

/-- `ℤ`-linear simplicial boundary operator `∂_{k+1} : C_{k+1}(T_N(F), ℤ) →ₗ[ℤ] C_k(T_N(F), ℤ)`. -/
noncomputable def titsBoundary (F : Type*) [Field F] (N k : ℕ) :
    (TitsSimplex F N (k + 1) →₀ ℤ) →ₗ[ℤ] (TitsSimplex F N k →₀ ℤ) :=
  Finsupp.lsum ℤ (fun s ↦
    { toFun := fun c ↦ c • simplexBoundaryChain s,
      map_add' := fun a b ↦ add_smul a b (simplexBoundaryChain s),
      map_smul' := fun r a ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] })

/-- Evaluation of `titsBoundary` on `Finsupp.single s 1`. -/
@[scoped simp] theorem titsBoundary_single_one {F : Type*} [Field F] {N k : ℕ}
    (s : TitsSimplex F N (k + 1)) :
    titsBoundary F N k (Finsupp.single s 1) = simplexBoundaryChain s := by
  simp only [titsBoundary, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, one_smul]

/-- Simplicial degree-zero augmentation `ε : C_0(T_N(F), ℤ) →ₗ[ℤ] ℤ`. -/
noncomputable def titsAugmentation (F : Type*) [Field F] (N : ℕ) :
    (TitsSimplex F N 0 →₀ ℤ) →ₗ[ℤ] ℤ where
  toFun z := z.sum (fun _ c ↦ c)
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' _ _ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.mul_sum]
    rfl

/-- Evaluation of `titsAugmentation` on `Finsupp.single v c`. -/
@[scoped simp] theorem titsAugmentation_single {F : Type*} [Field F] {N : ℕ}
    (v : TitsSimplex F N 0) (c : ℤ) : titsAugmentation F N (Finsupp.single v c) = c := by
  change (Finsupp.single v c).sum (fun _ n ↦ n) = c
  exact Finsupp.sum_single_index rfl

/-- Reduced chain complex law `ε ∘ ∂_1 = 0` on `T_N(F)`. -/
theorem titsAugmentation_comp_titsBoundary (F : Type*) [Field F] (N : ℕ) :
    (titsAugmentation F N).comp (titsBoundary F N 0) = 0 := by
  apply Finsupp.lhom_ext'
  intro s
  ext1
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    titsBoundary_single_one, simplexBoundaryChain]
  change titsAugmentation F N
    (∑ i : Fin 2, ((-1 : ℤ) ^ i.1) • Finsupp.single (faceTitsSimplex i s) 1) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    map_add, map_neg, titsAugmentation_single, add_neg_cancel]

/-- Fundamental simplicial chain complex identity `∂_k ∘ ∂_{k+1} = 0` on `T_N(F)`. -/
theorem titsBoundary_comp_titsBoundary (F : Type*) [Field F] (N k : ℕ) :
    (titsBoundary F N k).comp (titsBoundary F N (k + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext'
  intro s
  ext1
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    titsBoundary_single_one, simplexBoundaryChain, map_sum, map_smul, Finset.smul_sum, smul_smul]
  let term : Fin (k + 3) → Fin (k + 2) → (TitsSimplex F N k →₀ ℤ) := fun p q ↦
    ((-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ q.1) • Finsupp.single (faceTitsSimplex q (faceTitsSimplex p s)) 1
  change ∑ p : Fin (k + 3), ∑ q : Fin (k + 2), term p q = 0
  have hsplit : ∑ p : Fin (k + 3), ∑ q : Fin (k + 2), term p q =
      (∑ p : Fin (k + 3), ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 2) ↦ p ≤ q.castSucc),
        term p q) +
      (∑ p : Fin (k + 3), ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 2) ↦ q.castSucc < p),
        term p q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    have hp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin (k + 2) ↦ p ≤ q.castSucc) (term p)).symm
    have hn : Finset.univ.filter (fun q : Fin (k + 2) ↦ ¬ p ≤ q.castSucc) =
        Finset.univ.filter (fun q : Fin (k + 2) ↦ q.castSucc < p) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rwa [hn] at hp
  have hleft : ∑ p : Fin (k + 3), ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 2) ↦ p ≤ q.castSucc),
        term p q = ∑ i : Fin (k + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ i ≤ j),
        term i.castSucc j := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun q hq ↦ False.elim
      ((not_lt_of_ge (Finset.mem_filter.mp hq).2) (Fin.castSucc_lt_last q))), add_zero]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_le_castSucc_iff]
  have hright : ∑ p : Fin (k + 3), ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 2) ↦ q.castSucc < p),
        term p q = ∑ i : Fin (k + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ i ≤ j),
        term j.succ i := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun q hq ↦ False.elim
      (Fin.not_lt_zero _ (Finset.mem_filter.mp hq).2)), zero_add]
    have h1 : ∑ j : Fin (k + 2),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.castSucc < j.succ), term j.succ i =
        ∑ j : Fin (k + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i ≤ j),
          term j.succ i := by
      refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl))
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_iff_succ_le,
        Fin.succ_le_succ_iff]
    rw [h1]
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsplit, hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j hij ↦ ?_)
  dsimp only [term]
  rw [faceTitsSimplex_comp_succAbove (Finset.mem_filter.mp hij).2 s, ← add_smul]
  have hsign : (-1 : ℤ) ^ (i.castSucc).1 * (-1 : ℤ) ^ j.1 +
      (-1 : ℤ) ^ (j.succ).1 * (-1 : ℤ) ^ i.1 = 0 := by
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  rw [hsign, zero_smul]

/-- Reduced `d`-cycles `Z̃_d(T_N(F), ℤ)` of the Tits building via `LinearMap.ker`. -/
noncomputable def steinbergCycles (F : Type*) [Field F] (N : ℕ) :
    (d : ℕ) → Submodule ℤ (TitsSimplex F N d →₀ ℤ)
  | 0 => LinearMap.ker (titsAugmentation F N)
  | k + 1 => LinearMap.ker (titsBoundary F N k)

/-- Top-degree Steinberg module `St_N(F) = Z̃_{N-2}(T_N(F), ℤ)` guarded by `2 ≤ N`. -/
noncomputable def steinbergMod (F : Type*) [Field F] :
    (N : ℕ) → 2 ≤ N → Submodule ℤ (TitsSimplex F N (N - 2) →₀ ℤ)
  | 0, hN => False.elim (by omega)
  | 1, hN => False.elim (by omega)
  | k + 2, _ => steinbergCycles F (k + 2) k

/-- `ℤ`-torsion-freeness of `steinbergMod F N hN` (`2 ≤ N`). -/
theorem steinbergMod_torsionFree {F : Type*} [Field F] {N : ℕ} (hN : 2 ≤ N) :
    ∀ c : ℤ, c ≠ 0 → ∀ z ∈ steinbergMod F N hN, c • z = 0 → z = 0 := by
  intro c hc z _ hcz
  ext s
  have hs := congrArg (fun w : TitsSimplex F N (N - 2) →₀ ℤ ↦ w s) hcz
  simp only [Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left hc

/-- Constructing a `0`-simplex `[W]` of `T_N(F)`. -/
def mkZeroTitsSimplex {F : Type*} [Field F] {N : ℕ}
    (W : Submodule F (Fin N → F)) (hW : IsProperSubspace W) : TitsSimplex F N 0 :=
  ⟨fun _ ↦ W, ⟨fun _ ↦ hW, fun i j hij ↦
    False.elim (ne_of_lt hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))⟩⟩

/-- Constructing a `1`-simplex `[U < W]` of `T_N(F)`. -/
def mkOneTitsSimplex {F : Type*} [Field F] {N : ℕ}
    (U W : Submodule F (Fin N → F)) (hU : IsProperSubspace U) (hW : IsProperSubspace W)
    (hUW : U < W) : TitsSimplex F N 1 :=
  ⟨![U, W], ⟨fun i ↦ by
      fin_cases i
      · exact hU
      · exact hW,
    Fin.strictMono_iff_lt_succ.mpr (fun i ↦ (Fin.eq_zero i) ▸ hUW)⟩⟩

/-- Lower-star cone boundary formula `∂_1([U < W]) = [W] - [U]`. -/
theorem titsBoundary_mkOneTitsSimplex {F : Type*} [Field F] {N : ℕ}
    (U W : Submodule F (Fin N → F)) (hU : IsProperSubspace U) (hW : IsProperSubspace W)
    (hUW : U < W) : titsBoundary F N 0 (Finsupp.single (mkOneTitsSimplex U W hU hW hUW) 1) =
      Finsupp.single (mkZeroTitsSimplex W hW) 1 - Finsupp.single (mkZeroTitsSimplex U hU) 1 := by
  rw [titsBoundary_single_one, simplexBoundaryChain]
  change (∑ i : Fin 2, ((-1 : ℤ) ^ i.1) •
    Finsupp.single (faceTitsSimplex i (mkOneTitsSimplex U W hU hW hUW)) 1) = _
  rw [Fin.sum_univ_two]
  have hf0 : faceTitsSimplex 0 (mkOneTitsSimplex U W hU hW hUW) = mkZeroTitsSimplex W hW :=
    titsSimplex_ext (fun i ↦ by
      fin_cases i
      rfl)
  have hf1 : faceTitsSimplex 1 (mkOneTitsSimplex U W hU hW hUW) = mkZeroTitsSimplex U hU :=
    titsSimplex_ext (fun i ↦ by
      fin_cases i
      rfl)
  rw [hf0, hf1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  abel

/-- **Global Reduced Degree-Zero Acyclicity (`H̃_0(T_N(F), ℤ) = 0`) for `3 ≤ N`**. -/
theorem reducedH0_exact_of_three_le (F : Type*) [Field F] {N : ℕ} (hN : 3 ≤ N) :
    LinearMap.range (titsBoundary F N 0) = steinbergCycles F N 0 := by
  apply le_antisymm ((LinearMap.range_le_ker_iff).mpr (titsAugmentation_comp_titsBoundary F N))
  have hl_prop : ∀ {u : Fin N → F}, u ≠ 0 → IsProperSubspace (Submodule.span F {u}) := fun hu ↦
    isProperSubspace_of_finrank_bounds (by rw [finrank_span_singleton hu]) (by
      rw [finrank_span_singleton hu, Module.finrank_fin_fun]
      omega)
  let u0 : Fin N → F := fun i ↦ if i.1 = 0 then 1 else 0
  have hu0 : u0 ≠ 0 := fun h0 ↦ one_ne_zero (by
    simpa only [u0, ↓reduceIte, Pi.zero_apply] using congrFun h0 ⟨0, by omega⟩)
  let L0 := Submodule.span F {u0}
  have hL0 : IsProperSubspace L0 := hl_prop hu0
  let v0 := mkZeroTitsSimplex L0 hL0
  have hto_v0 : ∀ (x : TitsSimplex F N 0),
      Finsupp.single x (1 : ℤ) - Finsupp.single v0 1 ∈ LinearMap.range (titsBoundary F N 0) := by
    intro x
    obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff (x.1 0)).mp (x.2.1 0).1
    let L := Submodule.span F {u}
    have hL : IsProperSubspace L := hl_prop hu_ne
    have hstep1 : Finsupp.single x (1 : ℤ) - Finsupp.single (mkZeroTitsSimplex L hL) 1 ∈
        LinearMap.range (titsBoundary F N 0) := by
      have hle := (Submodule.span_singleton_le_iff_mem u (x.1 0)).mpr hu_mem
      by_cases heq : L = x.1 0
      · have hx_eq : x = mkZeroTitsSimplex L hL := titsSimplex_ext (fun i ↦ by
          fin_cases i
          exact heq.symm)
        rw [← hx_eq, sub_self]
        exact Submodule.zero_mem _
      · have hx_eq : x = mkZeroTitsSimplex (x.1 0) (x.2.1 0) := titsSimplex_ext (fun i ↦ by
          fin_cases i
          rfl)
        rw [hx_eq, ← titsBoundary_mkOneTitsSimplex L (x.1 0) hL (x.2.1 0) (lt_of_le_of_ne hle heq)]
        exact LinearMap.mem_range_self _ _
    have hstep2 : Finsupp.single (mkZeroTitsSimplex L hL) (1 : ℤ) - Finsupp.single v0 1 ∈
        LinearMap.range (titsBoundary F N 0) := by
      by_cases hLL : L0 = L
      · rw [titsSimplex_ext (s₁ := v0) (s₂ := mkZeroTitsSimplex L hL) (fun _ ↦ hLL), sub_self]
        exact Submodule.zero_mem _
      · have hd0 : Module.finrank F L0 = 1 := finrank_span_singleton hu0
        have hdL : Module.finrank F L = 1 := finrank_span_singleton hu_ne
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq L0 L
        have hm := Submodule.finrank_mono (le_sup_left : L0 ≤ L0 ⊔ L)
        have hP : IsProperSubspace (L0 ⊔ L) := isProperSubspace_of_finrank_bounds (by omega) (by
          rw [Module.finrank_fin_fun]
          omega)
        have hlt0 : L0 < L0 ⊔ L := lt_of_le_of_ne le_sup_left (fun heq ↦ hLL
          (Submodule.eq_of_le_of_finrank_eq (heq.symm ▸ le_sup_right) (hdL.trans hd0.symm)).symm)
        have hltL : L < L0 ⊔ L := lt_of_le_of_ne le_sup_right (fun heq ↦ hLL
          (Submodule.eq_of_le_of_finrank_eq (heq.symm ▸ le_sup_left) (hd0.trans hdL.symm)))
        have hsub : Finsupp.single (mkZeroTitsSimplex L hL) (1 : ℤ) - Finsupp.single v0 1 =
            titsBoundary F N 0 (Finsupp.single (mkOneTitsSimplex L0 (L0 ⊔ L) hL0 hP hlt0) 1 -
              Finsupp.single (mkOneTitsSimplex L (L0 ⊔ L) hL hP hltL) 1) := by
          rw [map_sub, titsBoundary_mkOneTitsSimplex, titsBoundary_mkOneTitsSimplex]
          abel
        exact hsub ▸ LinearMap.mem_range_self _ _
    have hsum_eq : Finsupp.single x (1 : ℤ) - Finsupp.single v0 1 =
        (Finsupp.single x 1 - Finsupp.single (mkZeroTitsSimplex L hL) 1) +
          (Finsupp.single (mkZeroTitsSimplex L hL) 1 - Finsupp.single v0 1) := by abel
    exact hsum_eq ▸ Submodule.add_mem _ hstep1 hstep2
  intro z hz
  have hz0 : ∑ x ∈ z.support, z x = 0 := hz
  have hid : ∑ x ∈ z.support, z x • Finsupp.single x (1 : ℤ) = z := by
    conv_rhs => rw [← z.sum_single]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hz_eq : z = ∑ x ∈ z.support, z x • (Finsupp.single x (1 : ℤ) - Finsupp.single v0 1) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hid]
    rw [← Finset.sum_smul, hz0, zero_smul, sub_zero]
  exact hz_eq ▸ Submodule.sum_mem _ (fun x _ ↦ Submodule.smul_mem _ (z x) (hto_v0 x))

/-! ### 4. Apartment Spheres, Weyl Sign Law, and Solomon-Tits Unipotent Independence -/

/-- Oriented apartment chart on `F^N` with frame `g ∈ GL_N(F)`, `σ ∈ S_N`, and weight `m ∈ ℤ`. -/
structure ApartmentChart (F : Type*) [Field F] (N : ℕ) where
  /-- Invertible linear frame `g ∈ GL_N(F)`. -/
  frame : GL (Fin N) F
  /-- Weyl permutation `σ ∈ S_N`. -/
  weylPerm : Equiv.Perm (Fin N)
  /-- Integral orientation weight `m ∈ ℤ`. -/
  orientationWeight : ℤ

/-- Extensionality for `ApartmentChart`. -/
@[scoped ext] theorem apartmentChart_ext {F : Type*} [Field F] {N : ℕ} {A₁ A₂ : ApartmentChart F N}
    (h₁ : A₁.frame = A₂.frame) (h₂ : A₁.weylPerm = A₂.weylPerm)
    (h₃ : A₁.orientationWeight = A₂.orientationWeight) : A₁ = A₂ := by
  cases A₁
  cases A₂
  congr

/-- Signed Weyl orientation weight `sgn(σ) * m ∈ ℤ` of an `ApartmentChart`. -/
def chartSignedWeight {F : Type*} [Field F] {N : ℕ} (A : ApartmentChart F N) : ℤ :=
  (Equiv.Perm.sign A.weylPerm : ℤ) * A.orientationWeight

/-- Predicate asserting a non-identity Weyl permutation, nonzero weight, and off-diagonal entry. -/
def IsTwistedApartmentChart {F : Type*} [Field F] {N : ℕ} (A : ApartmentChart F N) : Prop :=
  A.weylPerm ≠ 1 ∧ A.orientationWeight ≠ 0 ∧
    ∃ i j : Fin N, i ≠ j ∧ (A.frame : Matrix (Fin N) (Fin N) F) i j ≠ 0

/-- Coordinate prefix subspace `E_m ≤ F^N` of vectors vanishing at all indices `≥ m`. -/
def stdPrefixSubspace (F : Type*) [Field F] (N m : ℕ) : Submodule F (Fin N → F) :=
  LinearMap.ker ({ toFun := fun v (i : { i : Fin N // m ≤ i.1 }) ↦ v i.1
                   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (Fin N → F) →ₗ[F] ({ i : Fin N // m ≤ i.1 } → F))

/-- Membership in `stdPrefixSubspace F N m` holds iff `v i = 0` for all `m ≤ i`. -/
@[scoped simp] theorem mem_stdPrefixSubspace_iff {F : Type*} [Field F] {N m : ℕ} (v : Fin N → F) :
    v ∈ stdPrefixSubspace F N m ↔ ∀ i : Fin N, m ≤ i.1 → v i = 0 := by
  rw [stdPrefixSubspace, LinearMap.mem_ker]
  exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext (fun ⟨i, hi⟩ ↦ h i hi)⟩

/-- Exact dimension `finrank F (stdPrefixSubspace F N m) = m` (`m ≤ N`) and properness. -/
theorem finrank_and_proper_stdPrefixSubspace {F : Type*} [Field F] {N m : ℕ}
    [FiniteDimensional F (Fin N → F)] (hm : m ≤ N) :
    Module.finrank F (stdPrefixSubspace F N m) = m ∧
      (1 ≤ m → m + 1 ≤ N → IsProperSubspace (stdPrefixSubspace F N m)) := by
  let emb : (Fin m → F) →ₗ[F] (Fin N → F) := LinearMap.pi (fun i ↦
    if hi : i.1 < m then LinearMap.proj (R := F) (⟨i.1, hi⟩ : Fin m) else 0)
  have hinj : Function.Injective emb := fun u v huv ↦ funext (fun k ↦ by
    have hk := congrFun huv ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩
    simpa only [emb, LinearMap.pi_apply, k.2, ↓reduceDIte, LinearMap.proj_apply] using hk)
  have hrange : LinearMap.range emb = stdPrefixSubspace F N m := by
    apply le_antisymm
    · rintro w ⟨u, rfl⟩
      rw [mem_stdPrefixSubspace_iff]
      intro i hi
      simp only [emb, LinearMap.pi_apply, not_lt_of_ge hi, ↓reduceDIte, LinearMap.zero_apply]
    · intro w hw
      refine ⟨fun k ↦ w ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩, funext (fun i ↦ ?_)⟩
      by_cases hi : i.1 < m
      · simp only [emb, LinearMap.pi_apply, hi, ↓reduceDIte, LinearMap.proj_apply]
      · simp only [emb, LinearMap.pi_apply, hi, ↓reduceDIte, LinearMap.zero_apply]
        exact ((mem_stdPrefixSubspace_iff w).mp hw i (Nat.le_of_not_lt hi)).symm
  have hfr : Module.finrank F (stdPrefixSubspace F N m) = m := by
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  refine ⟨hfr, fun h1 hmN ↦ isProperSubspace_of_finrank_bounds ?_ ?_⟩
  · rwa [hfr]
  · rwa [hfr, Module.finrank_fin_fun]

/-- Subspace `W_m(g, σ)` spanned by the first `m` `σ`-permuted columns of `g`. -/
def framePermSubspace {F : Type*} [Field F] {N : ℕ}
    (g : Matrix (Fin N) (Fin N) F) (σ : Equiv.Perm (Fin N)) (m : ℕ) : Submodule F (Fin N → F) :=
  Submodule.map (Matrix.mulVecLin (g.submatrix (fun x ↦ x) σ)) (stdPrefixSubspace F N m)

/-- Column-scaling invariance of `framePermSubspace` under right diagonal multiplication. -/
theorem framePermSubspace_mul_diagonal {F : Type*} [Field F] {N : ℕ}
    (g : Matrix (Fin N) (Fin N) F) (u : Fin N → Fˣ) (σ : Equiv.Perm (Fin N)) (m : ℕ) :
    framePermSubspace (g * Matrix.diagonal (fun j ↦ (u j : F))) σ m = framePermSubspace g σ m := by
  have hsub : (g * Matrix.diagonal (fun j ↦ (u j : F))).submatrix (fun x ↦ x) σ =
      g.submatrix (fun x ↦ x) σ * Matrix.diagonal (fun j ↦ (u (σ j) : F)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmap : Submodule.map
      (Matrix.mulVecLin (Matrix.diagonal (fun j ↦ (u (σ j) : F)))) (stdPrefixSubspace F N m) =
      stdPrefixSubspace F N m := by
    apply le_antisymm
    · rintro w ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_stdPrefixSubspace_iff] at hv
      rw [mem_stdPrefixSubspace_iff]
      intro i hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, hv i hi, mul_zero]
    · intro v hv
      refine ⟨fun j ↦ ((u (σ j))⁻¹ : Fˣ) * v j, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_stdPrefixSubspace_iff]
        intro i hi
        rw [(mem_stdPrefixSubspace_iff v).mp hv i hi, mul_zero]
      · ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, ← mul_assoc,
          Units.mul_inv, one_mul]
  rw [framePermSubspace, hsub, Matrix.mulVecLin_mul, Submodule.map_comp, hmap]
  rfl

private theorem frame_linearEquiv_apply {F : Type*} [Field F] {N : ℕ}
    (g : GL (Fin N) F) (σ : Equiv.Perm (Fin N)) (x : Fin N → F) :
    Matrix.mulVecLin ((g : Matrix (Fin N) (Fin N) F).submatrix (fun r ↦ r) σ) x =
      (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv (x ∘ σ.symm) := by
  ext i
  change ∑ j : Fin N, (g : Matrix (Fin N) (Fin N) F) i (σ j) * x j =
    ∑ j : Fin N, (g : Matrix (Fin N) (Fin N) F) i j * x (σ.symm j)
  exact Fintype.sum_equiv σ _ _ (fun j ↦ by simp only [Equiv.symm_apply_apply])

/-- Every `g ∈ GL_N(F)` and `σ ∈ S_N` defines a valid top-degree Tits flag when `d + 2 = N`. -/
theorem isTitsSimplex_apartmentFlag {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) (σ : Equiv.Perm (Fin N)) :
    IsTitsSimplex (fun i : Fin (d + 1) ↦
      framePermSubspace (g : Matrix (Fin N) (Fin N) F) σ (i.1 + 1)) := by
  let permEq : (Fin N → F) ≃ₗ[F] (Fin N → F) :=
    { toFun := fun x ↦ x ∘ σ.symm, invFun := fun x ↦ x ∘ σ
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext (fun j ↦ congrArg x (Equiv.symm_apply_apply σ j))
      right_inv := fun x ↦ funext (fun j ↦ congrArg x (Equiv.apply_symm_apply σ j)) }
  let linEquiv := permEq.trans (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have hlin : Matrix.mulVecLin ((g : Matrix (Fin N) (Fin N) F).submatrix (fun r ↦ r) σ) =
      linEquiv.toLinearMap := LinearMap.ext (frame_linearEquiv_apply g σ)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi_lt : i.1 < d + 1 := i.2
    have hfr : Module.finrank F
        (framePermSubspace (g : Matrix (Fin N) (Fin N) F) σ (i.1 + 1)) = i.1 + 1 := by
      rw [framePermSubspace, hlin, LinearEquiv.finrank_map_eq,
        (finrank_and_proper_stdPrefixSubspace (by omega : i.1 + 1 ≤ N)).1]
    refine isProperSubspace_of_finrank_bounds (by
      rw [hfr]
      omega) (by
      rw [hfr, Module.finrank_fin_fun]
      omega)
  · dsimp only
    rw [framePermSubspace, framePermSubspace, hlin]
    refine Submodule.map_strictMono_of_injective linEquiv.injective (lt_of_le_of_ne ?_ ?_)
    · intro v hv
      rw [mem_stdPrefixSubspace_iff] at hv ⊢
      have hij_v : i.1 < j.1 := hij
      exact fun r hr ↦ hv r (by omega)
    · intro heq
      have hi_lt : i.1 < d + 1 := i.2
      have hj_lt : j.1 < d + 1 := j.2
      have hf₁ := (finrank_and_proper_stdPrefixSubspace (F := F) (N := N) (m := i.1 + 1)
        (by omega)).1
      have hf₂ := (finrank_and_proper_stdPrefixSubspace (F := F) (N := N) (m := j.1 + 1)
        (by omega)).1
      rw [heq] at hf₁
      have hij_lt : i.1 < j.1 := hij
      omega

/-- Top-dimensional chamber `C(g, σ) : TitsSimplex F N d` (`d + 2 = N`). -/
def apartmentChamber {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) (σ : Equiv.Perm (Fin N)) : TitsSimplex F N d :=
  ⟨fun i ↦ framePermSubspace (g : Matrix (Fin N) (Fin N) F) σ (i.1 + 1),
    isTitsSimplex_apartmentFlag g hd σ⟩

/-- Chamber associated to an `ApartmentChart` at top degree `d + 2 = N`. -/
def chartChamber {F : Type*} [Field F] {N d : ℕ} (A : ApartmentChart F N) (hd : d + 2 = N) :
    TitsSimplex F N d := apartmentChamber A.frame hd A.weylPerm

private theorem mem_framePermSubspace_col_iff {F : Type*} [Field F] {N : ℕ}
    (g : GL (Fin N) F) (σ : Equiv.Perm (Fin N)) (m : ℕ) (r : Fin N) :
    (fun i ↦ (g : Matrix (Fin N) (Fin N) F) i (σ r)) ∈
      framePermSubspace (g : Matrix (Fin N) (Fin N) F) σ m ↔ r.1 < m := by
  let er : Fin N → F := fun j ↦ if j = r then 1 else 0
  have hcol : (fun i ↦ (g : Matrix (Fin N) (Fin N) F) i (σ r)) =
      Matrix.mulVecLin ((g : Matrix (Fin N) (Fin N) F).submatrix (fun x ↦ x) σ) er := by
    ext i
    simp only [er, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hinj : Function.Injective
      (Matrix.mulVecLin ((g : Matrix (Fin N) (Fin N) F).submatrix (fun x ↦ x) σ)) := by
    intro u v huv
    rw [frame_linearEquiv_apply, frame_linearEquiv_apply] at huv
    have hlin := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective huv
    ext j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hlin (σ j)
  rw [hcol, framePermSubspace, Submodule.mem_map]
  refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun hrm ↦ ⟨er, ?_, rfl⟩⟩
  · rw [hinj hw_eq, mem_stdPrefixSubspace_iff] at hw
    by_contra hge
    have h0 := hw r (Nat.le_of_not_lt hge)
    simp only [er, ↓reduceIte] at h0
    exact one_ne_zero h0
  · rw [mem_stdPrefixSubspace_iff]
    intro i hi
    have hne : i ≠ r := fun h ↦ by
      have hv : i.1 = r.1 := congrArg Fin.val h
      omega
    simp only [er, hne, ↓reduceIte]

private theorem perm_eq_one_of_prefix_bound {N d : ℕ} (hd : d + 2 = N) (τ : Equiv.Perm (Fin N))
    (hb : ∀ j : Fin N, j.1 < d + 1 → (τ j).1 ≤ j.1) : τ = 1 := by
  have hfix : ∀ (m : ℕ) (hm : m < N), τ ⟨m, hm⟩ = ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hτ_lt_N : (τ ⟨m, hm⟩).1 < N := (τ ⟨m, hm⟩).2
      by_cases hlt : (τ ⟨m, hm⟩).1 < m
      · have hv := congrArg Fin.val (τ.injective (ih (τ ⟨m, hm⟩).1 hlt hτ_lt_N))
        exact False.elim (by
          dsimp at hv
          omega)
      · have hge : m ≤ (τ ⟨m, hm⟩).1 := Nat.le_of_not_lt hlt
        apply Fin.ext
        change (τ ⟨m, hm⟩).1 = m
        by_cases hmd : m < d + 1
        · have hle : (τ ⟨m, hm⟩).1 ≤ m := hb ⟨m, hm⟩ hmd
          omega
        · omega
  exact Equiv.ext (fun ⟨m, hm⟩ ↦ hfix m hm)

/-- Distinct Weyl permutations `σ₁ ≠ σ₂` yield distinct chambers `C(g, σ₁) ≠ C(g, σ₂)`. -/
theorem apartmentChamber_injective {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) : Function.Injective (apartmentChamber g hd) := by
  intro σ₁ σ₂ hEq
  refine inv_mul_eq_one.mp (perm_eq_one_of_prefix_bound hd (σ₁⁻¹ * σ₂) (fun j hj ↦ ?_))
  let idx : Fin (d + 1) := ⟨j.1, hj⟩
  have hsub_eq : (apartmentChamber g hd σ₁).1 idx = (apartmentChamber g hd σ₂).1 idx :=
    congrArg (fun s : TitsSimplex F N d ↦ s.1 idx) hEq
  have hmem₂ := (mem_framePermSubspace_col_iff g σ₂ (idx.1 + 1) j).mpr (Nat.lt_succ_self j.1)
  dsimp only [apartmentChamber] at hsub_eq
  rw [← hsub_eq] at hmem₂
  have hcol_rw : (fun i ↦ (g : Matrix (Fin N) (Fin N) F) i (σ₂ j)) =
      (fun i ↦ (g : Matrix (Fin N) (Fin N) F) i (σ₁ ((σ₁⁻¹ * σ₂) j))) :=
    congrArg (fun p : Equiv.Perm (Fin N) ↦ fun i ↦ (g : Matrix (Fin N) (Fin N) F) i (p j))
      (mul_inv_cancel_left σ₁ σ₂).symm
  rw [hcol_rw, mem_framePermSubspace_col_iff] at hmem₂
  have hlt_j : ((σ₁⁻¹ * σ₂) j).1 < j.1 + 1 := hmem₂
  omega

/-- Fundamental modular apartment cycle `[A_g] = ∑_{σ ∈ S_N} sgn(σ) [C(g, σ)]`. -/
noncomputable def apartmentCycle {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) : TitsSimplex F N d →₀ ℤ :=
  ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • Finsupp.single (apartmentChamber g hd σ) 1

/-- Evaluation of `apartmentCycle g hd` on `C(g, τ)` equals `sgn(τ)`. -/
theorem apartmentCycle_apply_chamber {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) (τ : Equiv.Perm (Fin N)) :
    apartmentCycle g hd (apartmentChamber g hd τ) = (Equiv.Perm.sign τ : ℤ) := by
  classical
  change Finsupp.lapply (R := ℤ) (apartmentChamber g hd τ) (apartmentCycle g hd) = _
  rw [apartmentCycle, map_sum, Finset.sum_eq_single τ]
  · simp only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro σ _ hστ
    have hne : apartmentChamber g hd τ ≠ apartmentChamber g hd σ :=
      fun h ↦ hστ ((apartmentChamber_injective g hd h).symm)
    simp only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_zero]
  · intro hnt
    exact False.elim (hnt (Finset.mem_univ τ))

private theorem face_apartmentChamber_swap_eq {F : Type*} [Field F] {N k : ℕ}
    (g : GL (Fin N) F) (hd : (k + 1) + 2 = N) (i : Fin (k + 2)) (σ : Equiv.Perm (Fin N)) :
    faceTitsSimplex i (apartmentChamber g hd σ) = faceTitsSimplex i
        (apartmentChamber g hd (σ * Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) := by
  have hi_lt : i.1 < k + 2 := i.2
  let i₀ : Fin N := ⟨i.1, by omega⟩
  let i₁ : Fin N := ⟨i.1 + 1, by omega⟩
  refine titsSimplex_ext (fun j ↦ ?_)
  let m : ℕ := (i.succAbove j).1 + 1
  change framePermSubspace (g : Matrix (Fin N) (Fin N) F) σ m =
    framePermSubspace (g : Matrix (Fin N) (Fin N) F) (σ * Equiv.swap i₀ i₁) m
  have hm_ne : m ≠ i.1 + 1 := fun h ↦ Fin.succAbove_ne i j (Fin.ext (by
    dsimp [m] at h
    omega))
  have hswap_pres : ∀ r : Fin N, (Equiv.swap i₀ i₁ r).1 < m → r.1 < m := by
    intro r hr
    by_cases hr0 : r = i₀
    · rw [hr0, Equiv.swap_apply_left] at hr
      have hv1 : i.1 + 1 < m := hr
      have hr0_eq : r.1 = i.1 := congrArg Fin.val hr0
      omega
    · by_cases hr1 : r = i₁
      · rw [hr1, Equiv.swap_apply_right] at hr
        have hv0 : i.1 < m := hr
        have hr1_eq : r.1 = i.1 + 1 := congrArg Fin.val hr1
        omega
      · rwa [Equiv.swap_apply_of_ne_of_ne hr0 hr1] at hr
  have hle : ∀ τ : Equiv.Perm (Fin N), framePermSubspace (g : Matrix (Fin N) (Fin N) F) τ m ≤
        framePermSubspace (g : Matrix (Fin N) (Fin N) F) (τ * Equiv.swap i₀ i₁) m := by
    intro τ w ⟨v, hv, hw⟩
    refine ⟨v ∘ Equiv.swap i₀ i₁, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_stdPrefixSubspace_iff] at hv ⊢
      intro r hr
      apply hv (Equiv.swap i₀ i₁ r)
      by_contra hlt
      exact (Nat.not_le_of_lt (hswap_pres r (Nat.lt_of_not_le hlt))) hr
    · rw [← hw, frame_linearEquiv_apply, frame_linearEquiv_apply]
      congr 1
      ext r
      simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        Equiv.symm_swap, Equiv.swap_apply_self]
  refine le_antisymm (hle σ) ?_
  have hinv := hle (σ * Equiv.swap i₀ i₁)
  rwa [mul_assoc, Equiv.swap_mul_self, mul_one] at hinv

private theorem sum_sign_fin_two : ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) = 0 := by
  let S : ℤ := ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ)
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 2) 1))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
    rw [Equiv.coe_mulRight, map_mul, Equiv.Perm.sign_swap (by simp : (0 : Fin 2) ≠ 1),
      Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one]
  omega

/-- **Apartment Cocycle Exactness and Non-Vanishing Theorem**: `[A_g]` is a nonzero reduced
`d`-cycle in `steinbergCycles F N d` (Solomon 1969, Borel-Serre 1973, Section 8.5). -/
theorem apartmentCycle_mem_and_ne_zero {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (hd : d + 2 = N) :
    apartmentCycle g hd ∈ steinbergCycles F N d ∧ apartmentCycle g hd ≠ 0 := by
  have hne : apartmentCycle g hd ≠ 0 := fun hz ↦ by
    have h1 := apartmentCycle_apply_chamber g hd 1
    rw [hz, Finsupp.coe_zero, Pi.zero_apply, Equiv.Perm.sign_one, Units.val_one] at h1
    exact one_ne_zero h1.symm
  refine ⟨?_, hne⟩
  cases d with
  | zero =>
      have hN2 : N = 2 := by omega
      subst hN2
      change titsAugmentation F 2 (apartmentCycle g rfl) = 0
      rw [apartmentCycle, map_sum]
      have hbij : ∑ σ : Equiv.Perm (Fin 2), titsAugmentation F 2 ((Equiv.Perm.sign σ : ℤ) •
            Finsupp.single (apartmentChamber g rfl σ) 1) =
          ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) :=
        Finset.sum_congr rfl (fun σ _ ↦ by
          rw [map_smul, titsAugmentation_single, smul_eq_mul, mul_one])
      rw [hbij]
      exact sum_sign_fin_two
  | succ k =>
      change titsBoundary F N k (apartmentCycle g hd) = 0
      rw [apartmentCycle, map_sum]
      simp only [map_smul, titsBoundary_single_one, simplexBoundaryChain, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ ↦ ?_)
      have hi_lt : i.1 < k + 2 := i.2
      let i₀ : Fin N := ⟨i.1, by omega⟩
      let i₁ : Fin N := ⟨i.1 + 1, by omega⟩
      have hi01 : i₀ ≠ i₁ := fun h ↦ by
        have hv : i.1 = i.1 + 1 := congrArg Fin.val h
        omega
      let S : TitsSimplex F N k →₀ ℤ := ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
        ((-1 : ℤ) ^ i.1 • Finsupp.single (faceTitsSimplex i (apartmentChamber g hd σ)) 1)
      change S = 0
      have hneg : S = -S := by
        dsimp only [S]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i₀ i₁))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
        simp only [Equiv.coe_mulRight]
        rw [← face_apartmentChamber_swap_eq g hd i σ, map_mul, Equiv.Perm.sign_swap hi01,
          Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, neg_smul]
      ext τ
      have hτ := congrArg (fun z : TitsSimplex F N k →₀ ℤ ↦ z τ) hneg
      rw [Finsupp.coe_neg, Pi.neg_apply] at hτ
      rw [Finsupp.coe_zero, Pi.zero_apply]
      omega

/-- Top-degree apartment class `[A_g] ∈ steinbergMod F N hN` for `2 ≤ N`. -/
noncomputable def topApartmentCycle {F : Type*} [Field F] {N : ℕ}
    (g : GL (Fin N) F) (hN : 2 ≤ N) : TitsSimplex F N (N - 2) →₀ ℤ := apartmentCycle g (by omega)

/-- `topApartmentCycle g hN` lies in `steinbergMod F N hN` and is nonzero for `g ∈ GL_N(F)`. -/
theorem topApartmentCycle_mem_steinbergMod {F : Type*} [Field F] {N : ℕ}
    (g : GL (Fin N) F) (hN : 2 ≤ N) :
    topApartmentCycle g hN ∈ steinbergMod F N hN ∧ topApartmentCycle g hN ≠ 0 := by
  match N, hN with
  | 0, hN => exact False.elim (by omega)
  | 1, hN => exact False.elim (by omega)
  | _ + 2, _ => exact apartmentCycle_mem_and_ne_zero g rfl

/-- Right Weyl column permutation matrix `P(w) ∈ GL_N(R)` for `w ∈ S_N`. -/
noncomputable def permGL (R : Type*) [CommRing R] {N : ℕ} (w : Equiv.Perm (Fin N)) :
    GL (Fin N) R :=
  Matrix.GeneralLinearGroup.mk'' ((1 : Matrix (Fin N) (Fin N) R).submatrix (Equiv.refl _) w) (by
    rw [Equiv.coe_refl, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with hs | hs
    · rw [hs, Units.val_one, Int.cast_one]
      exact isUnit_one
    · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact isUnit_one.neg)

/-- Alternating Weyl sign law `[A_{g P(w)}] = sgn(w) • [A_g]`. -/
theorem apartmentCycle_mul_permGL {F : Type*} [Field F] {N d : ℕ}
    (g : GL (Fin N) F) (w : Equiv.Perm (Fin N)) (hd : d + 2 = N) :
    apartmentCycle (g * permGL F w) hd = (Equiv.Perm.sign w : ℤ) • apartmentCycle g hd := by
  let G : Matrix (Fin N) (Fin N) F := g
  let P : Matrix (Fin N) (Fin N) F := (1 : Matrix (Fin N) (Fin N) F).submatrix (Equiv.refl _) w
  have hch : ∀ σ : Equiv.Perm (Fin N),
      apartmentChamber (g * permGL F w) hd σ = apartmentChamber g hd (w * σ) := by
    intro σ
    refine titsSimplex_ext (fun i ↦ ?_)
    have hmat : (G * P).submatrix (fun x ↦ x) σ = G.submatrix (fun x ↦ x) (w * σ) := by
      ext r c
      simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.coe_refl, id_eq,
        Matrix.one_apply, Equiv.Perm.mul_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change framePermSubspace (G * P) σ (i.1 + 1) = framePermSubspace G (w * σ) (i.1 + 1)
    rw [framePermSubspace, framePermSubspace, hmat]
  rw [apartmentCycle, apartmentCycle, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft w)]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  simp only [Equiv.coe_mulLeft, hch σ, smul_smul, map_mul, Units.val_mul]
  have hsq : (Equiv.Perm.sign w : ℤ) * (Equiv.Perm.sign w : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with hw | hw
    · rw [hw, Units.val_one, mul_one]
    · rw [hw, Units.val_neg, Units.val_one, neg_mul_neg, mul_one]
  rw [← mul_assoc, hsq, one_mul]

/-- Unit lower-triangular matrix `u(c) ∈ M_N(R)` parametrized by strictly lower entries. -/
def unitLowerMatrix {R : Type*} [CommRing R] {N : ℕ}
    (c : { p : Fin N × Fin N // p.2 < p.1 } → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if h : j < i then c ⟨(i, j), h⟩ else if i = j then 1 else 0

/-- Every `unitLowerMatrix c` has determinant `1`. -/
theorem det_unitLowerMatrix {R : Type*} [CommRing R] {N : ℕ}
    (c : { p : Fin N × Fin N // p.2 < p.1 } → R) : (unitLowerMatrix c).det = 1 := by
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    refine Finset.prod_eq_one (fun i _ ↦ ?_)
    simp only [Equiv.Perm.coe_one, id_eq, unitLowerMatrix, Matrix.of_apply, lt_irrefl,
       ↓reduceDIte, ↓reduceIte]
  · intro σ _ hσ1
    have hex : ∃ i : Fin N, σ i < i := by
      by_contra hall
      push Not at hall
      have heq_all := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Fin.le_iff_val_le_val.mp (hall i))).mp
        (Equiv.sum_comp σ (fun k : Fin N ↦ k.1)).symm
      exact hσ1 (Equiv.ext (fun i ↦ Fin.ext (heq_all i (Finset.mem_univ i)).symm))
    rcases hex with ⟨i, hi⟩
    have hzero : unitLowerMatrix c (σ i) i = 0 := by
      simp only [unitLowerMatrix, Matrix.of_apply, not_lt_of_gt hi, ne_of_lt hi,
        ↓reduceDIte, ↓reduceIte]
    have hprod0 : (∏ k : Fin N, unitLowerMatrix c (σ k) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0, mul_zero]
  · intro hn1
    exact False.elim (hn1 (Finset.mem_univ 1))

/-- Invertible unit lower-triangular element `unitLowerGL c ∈ GL_N(R)` (`det = 1`). -/
noncomputable def unitLowerGL {R : Type*} [CommRing R] {N : ℕ}
    (c : { p : Fin N × Fin N // p.2 < p.1 } → R) : GL (Fin N) R :=
  Matrix.GeneralLinearGroup.mk'' (unitLowerMatrix c) (det_unitLowerMatrix c ▸ isUnit_one)

private theorem unitLowerGL_inv_mul_still_unitLower {F : Type*} [Field F] {N : ℕ}
    (c₁ c₂ : { p : Fin N × Fin N // p.2 < p.1 } → F) :
    (∀ i : Fin N, (((unitLowerGL c₂)⁻¹ * unitLowerGL c₁ : GL (Fin N) F) :
        Matrix (Fin N) (Fin N) F) i i = 1) ∧
      (∀ i j : Fin N, i < j → (((unitLowerGL c₂)⁻¹ * unitLowerGL c₁ : GL (Fin N) F) :
        Matrix (Fin N) (Fin N) F) i j = 0) := by
  let v : Matrix (Fin N) (Fin N) F := ((unitLowerGL c₂)⁻¹ * unitLowerGL c₁ : GL (Fin N) F)
  have hmul : unitLowerMatrix c₂ * v = unitLowerMatrix c₁ := by
    change ((unitLowerGL c₂ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) * v =
      ((unitLowerGL c₁ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F)
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel_left]
  have hrow : ∀ (m : ℕ) (hm : m < N) (j : Fin N),
      (m < j.1 → v ⟨m, hm⟩ j = 0) ∧ (m = j.1 → v ⟨m, hm⟩ j = 1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm j
      let i : Fin N := ⟨m, hm⟩
      have hentry := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k < i),
        add_comm] at hentry
      have hdiag : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k < i),
          unitLowerMatrix c₂ i k * v k j = v i j := by
        rw [Finset.sum_eq_single i]
        · simp only [unitLowerMatrix, Matrix.of_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul]
        · intro k hk hki
          simp only [unitLowerMatrix, Matrix.of_apply, (Finset.mem_filter.mp hk).2, Ne.symm hki,
            ↓reduceDIte, ↓reduceIte, zero_mul]
        · intro hni
          exact False.elim (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩))
      rw [hdiag] at hentry
      refine ⟨fun hij ↦ ?_, fun hij_eq ↦ ?_⟩
      · have htail0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k < i),
            unitLowerMatrix c₂ i k * v k j = 0 := Finset.sum_eq_zero (fun k hk ↦ by
          have hk_lt : k.1 < m := (Finset.mem_filter.mp hk).2
          rw [(ih k.1 hk_lt k.2 j).1 (Nat.lt_trans hk_lt hij), mul_zero])
        have hij' : i < j := hij
        have hrhs0 : unitLowerMatrix c₁ i j = 0 := by
          simp only [unitLowerMatrix, Matrix.of_apply, not_lt_of_gt hij', ne_of_lt hij',
            ↓reduceDIte, ↓reduceIte]
        rwa [htail0, add_zero, hrhs0] at hentry
      · subst hij_eq
        have htail0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k < i),
            unitLowerMatrix c₂ i k * v k i = 0 := Finset.sum_eq_zero (fun k hk ↦ by
          have hk_lt : k.1 < j.1 := (Finset.mem_filter.mp hk).2
          rw [(ih k.1 hk_lt k.2 i).1 hk_lt, mul_zero])
        have hrhs1 : unitLowerMatrix c₁ i i = 1 := by
          simp only [unitLowerMatrix, Matrix.of_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rwa [htail0, add_zero, hrhs1] at hentry
  exact ⟨fun i ↦ (hrow i.1 i.2 i).2 rfl, fun i j hij ↦ (hrow i.1 i.2 j).1 hij⟩

/-- **Bruhat-Solomon Unipotent Opposition Theorem**:
`C(u(c₁), σ) = C(u(c₂), 1)` iff `σ = 1` and `c₁ = c₂`. -/
theorem apartmentChamber_unitLowerGL_eq_one_iff {F : Type*} [Field F] {N d : ℕ}
    (hd : d + 2 = N) (c₁ c₂ : { p : Fin N × Fin N // p.2 < p.1 } → F) (σ : Equiv.Perm (Fin N)) :
    apartmentChamber (unitLowerGL c₁) hd σ = apartmentChamber (unitLowerGL c₂) hd 1 ↔
      σ = 1 ∧ c₁ = c₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hσ, hc⟩ ↦ by rw [hσ, hc]⟩
  let v : GL (Fin N) F := (unitLowerGL c₂)⁻¹ * unitLowerGL c₁
  have hv_tri := unitLowerGL_inv_mul_still_unitLower c₁ c₂
  have hmul_map : ∀ (g₁ g₂ : GL (Fin N) F) (τ : Equiv.Perm (Fin N)) (i : Fin (d + 1)),
      Submodule.map (Matrix.mulVecLin (g₁ : Matrix (Fin N) (Fin N) F))
        ((apartmentChamber g₂ hd τ).1 i) = (apartmentChamber (g₁ * g₂) hd τ).1 i := by
    intro g₁ g₂ τ i
    dsimp only [apartmentChamber, framePermSubspace]
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul]
    congr 2
  have hv_ch : ∀ i : Fin (d + 1), framePermSubspace (v : Matrix (Fin N) (Fin N) F) σ (i.1 + 1) =
      stdPrefixSubspace F N (i.1 + 1) := by
    intro i
    have h₁ := hmul_map (unitLowerGL c₂)⁻¹ (unitLowerGL c₁) σ i
    have h₂ := hmul_map (unitLowerGL c₂)⁻¹ (unitLowerGL c₂) 1 i
    rw [hEq, h₂, inv_mul_cancel] at h₁
    have hone : ((apartmentChamber (1 : GL (Fin N) F) hd 1).1 i) =
        stdPrefixSubspace F N (i.1 + 1) := by
      dsimp only [apartmentChamber, framePermSubspace]
      have hsub1 : ((1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F).submatrix (fun x ↦ x)
          (1 : Equiv.Perm (Fin N)) = 1 := rfl
      rw [hsub1, Matrix.mulVecLin_one, Submodule.map_id]
    exact h₁.symm.trans hone
  have hσ1 : σ = 1 := by
    refine perm_eq_one_of_prefix_bound hd σ (fun j hj ↦ ?_)
    let idx : Fin (d + 1) := ⟨j.1, hj⟩
    have hcol := (mem_framePermSubspace_col_iff v σ (idx.1 + 1) j).mpr (Nat.lt_succ_self j.1)
    rw [hv_ch idx, mem_stdPrefixSubspace_iff] at hcol
    by_contra hgt
    have hzero := hcol (σ j) (by
      dsimp [idx]
      omega)
    rw [hv_tri.1 (σ j)] at hzero
    exact one_ne_zero hzero
  subst hσ1
  have hv_one : (v : Matrix (Fin N) (Fin N) F) = 1 := by
    ext i j
    by_cases hij_lt : j < i
    · have hij_v : j.1 < i.1 := hij_lt
      have hi_lt : i.1 < N := i.2
      let idx : Fin (d + 1) := ⟨j.1, by omega⟩
      have hcol := (mem_framePermSubspace_col_iff v 1 (idx.1 + 1) j).mpr (Nat.lt_succ_self j.1)
      rw [hv_ch idx, mem_stdPrefixSubspace_iff] at hcol
      rw [Matrix.one_apply_ne (ne_of_gt hij_lt)]
      exact hcol i (by
        dsimp [idx]
        omega)
    · by_cases hij_eq : i = j
      · subst hij_eq
        rw [Matrix.one_apply_eq]
        exact hv_tri.1 i
      · rw [Matrix.one_apply_ne hij_eq]
        exact hv_tri.2 i j (lt_of_le_of_ne (not_lt.mp hij_lt) hij_eq)
  have heq_gl : unitLowerGL c₁ = unitLowerGL c₂ :=
    (inv_mul_eq_one.mp (Matrix.GeneralLinearGroup.ext (fun i j ↦
      congrFun (congrFun hv_one i) j))).symm
  refine ⟨rfl, ?_⟩
  ext ⟨⟨i, j⟩, hij⟩
  have hm := congrFun (congrFun
    (congrArg (fun g : GL (Fin N) F ↦ (g : Matrix (Fin N) (Fin N) F)) heq_gl) i) j
  simpa only [unitLowerGL, Matrix.GeneralLinearGroup.val_mk'', unitLowerMatrix,
    Matrix.of_apply, hij, ↓reduceDIte] using hm

/-- **Kronecker Opposition Pairing and `ℤ`-Linear Independence of Unipotent Apartment Classes**. -/
theorem unipotent_apartmentCycle_kronecker_and_linearIndependent {F : Type*} [Field F] {N d : ℕ}
    (hd : d + 2 = N) :
    (∀ c : { p : Fin N × Fin N // p.2 < p.1 } → F,
      apartmentCycle (unitLowerGL c) hd (apartmentChamber (unitLowerGL c) hd 1) = 1) ∧
      (∀ c₁ c₂ : { p : Fin N × Fin N // p.2 < p.1 } → F, c₁ ≠ c₂ →
        apartmentCycle (unitLowerGL c₁) hd (apartmentChamber (unitLowerGL c₂) hd 1) = 0) ∧
      LinearIndependent ℤ (fun c : { p : Fin N × Fin N // p.2 < p.1 } → F ↦
        apartmentCycle (unitLowerGL c) hd) := by
  classical
  have hkron_eq : ∀ c : { p : Fin N × Fin N // p.2 < p.1 } → F,
      apartmentCycle (unitLowerGL c) hd (apartmentChamber (unitLowerGL c) hd 1) = 1 := fun c ↦ by
    rw [apartmentCycle_apply_chamber, Equiv.Perm.sign_one, Units.val_one]
  have hkron_ne : ∀ c₁ c₂ : { p : Fin N × Fin N // p.2 < p.1 } → F, c₁ ≠ c₂ →
      apartmentCycle (unitLowerGL c₁) hd (apartmentChamber (unitLowerGL c₂) hd 1) = 0 := by
    intro c₁ c₂ hc
    change Finsupp.lapply (R := ℤ) (apartmentChamber (unitLowerGL c₂) hd 1)
      (apartmentCycle (unitLowerGL c₁) hd) = 0
    rw [apartmentCycle, map_sum]
    refine Finset.sum_eq_zero (fun σ _ ↦ ?_)
    have hne : apartmentChamber (unitLowerGL c₂) hd 1 ≠ apartmentChamber (unitLowerGL c₁) hd σ :=
      fun h ↦ hc ((apartmentChamber_unitLowerGL_eq_one_iff hd c₁ c₂ σ).mp h.symm).2
    simp only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_zero]
  refine ⟨hkron_eq, hkron_ne, linearIndependent_iff'.mpr (fun s g hsum c₀ hc₀ ↦ ?_)⟩
  have heval := congrArg (Finsupp.lapply (R := ℤ) (apartmentChamber (unitLowerGL c₀) hd 1)) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single c₀] at heval
  · simpa only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply, hkron_eq c₀,
      smul_eq_mul, mul_one] using heval
  · intro c _ hcc₀
    simp only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply, hkron_ne c c₀ hcc₀,
      smul_eq_mul, mul_zero]
  · intro hnc₀
    exact False.elim (hnc₀ hc₀)

/-- `K`-valued modular unipotent apartment vector in `TitsSimplex F N d → K`. -/
noncomputable def unipotentApartmentVec (K : Type*) [Field K] {F : Type*} [Field F] {N d : ℕ}
    (hd : d + 2 = N) (c : { p : Fin N × Fin N // p.2 < p.1 } → F) : TitsSimplex F N d → K :=
  fun s ↦ (apartmentCycle (unitLowerGL c) hd s : K)

/-- Kronecker evaluation of `unipotentApartmentVec K hd` on base chambers. -/
theorem unipotentApartmentVec_apply_base (K : Type*) [Field K] {F : Type*} [Field F] {N d : ℕ}
    (hd : d + 2 = N) (c : { p : Fin N × Fin N // p.2 < p.1 } → F) :
    unipotentApartmentVec K hd c (apartmentChamber (unitLowerGL c) hd 1) = 1 := by
  simp only [unipotentApartmentVec,
    (unipotent_apartmentCycle_kronecker_and_linearIndependent hd).1 c, Int.cast_one]

/-- Solomon apartment subspace `St_N^Sol(F, K)` spanned over `K` by unipotent apartment classes. -/
noncomputable def solomonSubspace (K : Type*) [Field K] (F : Type*) [Field F]
    (N d : ℕ) (hd : d + 2 = N) : Submodule K (TitsSimplex F N d → K) :=
  Submodule.span K (Set.range (unipotentApartmentVec K (F := F) hd))

private theorem card_strictly_lower_indices (N : ℕ) :
    Fintype.card { p : Fin N × Fin N // p.2 < p.1 } = Nat.choose N 2 := by
  induction N with
  | zero =>
      simp only [Nat.choose_zero_succ]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨i, _⟩, _⟩ ↦ False.elim (Nat.not_lt_zero _ i.2)⟩
  | succ n ih =>
      let e : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 } ≃
          { p : Fin n × Fin n // p.2 < p.1 } ⊕ Fin n :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
            if hi : i.1 < n then Sum.inl ⟨(⟨i.1, hi⟩, ⟨j.1, Nat.lt_trans hij hi⟩), hij⟩
            else Sum.inr ⟨j.1, by
              have hij_v : j.1 < i.1 := hij
              have hi_lt : i.1 < n + 1 := i.2
              omega⟩
          invFun := fun s ↦ match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr j => ⟨(Fin.last n, j.castSucc), Fin.castSucc_lt_last j⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
            by_cases hi : i.1 < n
            · simp only [hi, ↓reduceDIte]
              exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
            · simp only [hi, ↓reduceDIte]
              have hi_lt : i.1 < n + 1 := i.2
              have hi_eq : i = Fin.last n := Fin.ext (by
                change i.1 = n
                omega)
              subst hi_eq
              exact Subtype.ext (Prod.ext rfl (Fin.ext rfl))
          right_inv := fun s ↦ by
            cases s with
            | inl p =>
                rcases p with ⟨⟨i, j⟩, hij⟩
                simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
            | inr j => simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.val_castSucc] }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]

/-- **Solomon's Finite-Field Steinberg Dimension Theorem**: `finrank = q ^ (N * (N - 1) / 2)`. -/
theorem solomonSubspace_finrank_eq_pow_choose (K : Type*) [Field K]
    (F : Type*) [Field F] [Fintype F] {N d q : ℕ} (hN : 2 ≤ N) (hd : d + 2 = N)
    (hq_eq : Fintype.card F = q) (hq : 2 ≤ q) (hEven : Even (N * (N - 1))) :
    FiniteDimensional K (solomonSubspace K F N d hd) ∧ 2 ≤ N ∧ 2 ≤ q ∧
      Module.finrank K (solomonSubspace K F N d hd) = q ^ (N * (N - 1) / 2) := by
  classical
  rcases hEven with ⟨_, _⟩
  have hkron := unipotent_apartmentCycle_kronecker_and_linearIndependent (F := F) hd
  have hinj_K : LinearIndependent K (unipotentApartmentVec K (F := F) hd) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c₀
    have heval := congrFun hg (apartmentChamber (unitLowerGL c₀) hd 1)
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single c₀] at heval
    · simpa only [Pi.smul_apply, unipotentApartmentVec_apply_base, smul_eq_mul,
        mul_one] using heval
    · intro c _ hcc₀
      simp only [Pi.smul_apply, unipotentApartmentVec, hkron.2.1 c c₀ hcc₀, Int.cast_zero,
        smul_eq_mul, mul_zero]
    · intro hnc₀
      exact False.elim (hnc₀ (Finset.mem_univ c₀))
  have hFD := FiniteDimensional.span_of_finite K
    (Set.finite_range (unipotentApartmentVec K (F := F) hd))
  have hdim : Module.finrank K (solomonSubspace K F N d hd) = q ^ Nat.choose N 2 := by
    rw [solomonSubspace, finrank_span_eq_card hinj_K, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, card_strictly_lower_indices, hq_eq]
  exact ⟨hFD, hN, hq, hdim.trans (congrArg (fun m ↦ q ^ m) (Nat.choose_two_right N))⟩

/-! ### 5. Borel-Serre Theorem 11.4 Virtual Duality Dimension Balance -/

/-- Real symmetric manifold dimension `r₁ (N(N+1)/2 - 1) + r₂ (N² - 1)` guarded by `2 ≤ N`. -/
def borelSerreSymDim : (N : ℕ) → 2 ≤ N → (r1 r2 : ℕ) → ℕ
  | 0, hN, _, _ => False.elim (by omega)
  | 1, hN, _, _ => False.elim (by omega)
  | d + 2, _, r1, r2 =>
      r1 * ((∑ k ∈ Finset.range (d + 2), k) + (d + 1)) + r2 * ((d + 1) * (d + 3))

/-- Rational split rank `rk_F(SL_N) = N - 1` of `T_N(F)` guarded by `2 ≤ N`. -/
def titsRationalRank : (N : ℕ) → 2 ≤ N → ℕ
  | 0, hN => False.elim (by omega)
  | 1, hN => False.elim (by omega)
  | d + 2, _ => d + 1

/-- Top simplicial / Steinberg homology degree `d_top = N - 2` of `T_N(F)` guarded by `2 ≤ N`. -/
def steinbergTopDegree : (N : ℕ) → 2 ≤ N → ℕ
  | 0, hN => False.elim (by omega)
  | 1, hN => False.elim (by omega)
  | d + 2, _ => d

/-- Borel-Serre virtual cohomological dimension `dim X - rk_F(SL_N)` (`2 ≤ N`). -/
def borelSerreVcd : (N : ℕ) → 2 ≤ N → (r1 r2 : ℕ) → ℕ
  | 0, hN, _, _ => False.elim (by omega)
  | 1, hN, _, _ => False.elim (by omega)
  | d + 2, _, r1, r2 =>
      r1 * ((∑ k ∈ Finset.range (d + 2), k) + (d + 1)) + r2 * ((d + 1) * (d + 3)) - (d + 1)

private theorem sum_range_eq_choose_two : (n : ℕ) → ∑ k ∈ Finset.range n, k = Nat.choose n 2
  | 0 => rfl
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_eq_choose_two m, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]

/-- **Borel-Serre Theorem 11.4 Corner Compactification and Rational `N(N-1)/2` Balance**. -/
theorem borelSerre_virtual_duality_balance {N r1 r2 : ℕ} (hN : 2 ≤ N)
    (hsig : 1 ≤ r1 + r2) (hEven : Even (N * (N - 1))) :
    titsRationalRank N hN ≤ borelSerreSymDim N hN r1 r2 ∧
      borelSerreVcd N hN r1 r2 + (steinbergTopDegree N hN + 1) = borelSerreSymDim N hN r1 r2 ∧
      Even (N * (N - 1)) ∧ borelSerreVcd N hN 1 0 = N * (N - 1) / 2 := by
  have hEven_out := hEven
  match N, hN with
  | 0, hN => exact False.elim (by omega)
  | 1, hN => exact False.elim (by omega)
  | d + 2, _ =>
      dsimp only [titsRationalRank, borelSerreSymDim, borelSerreVcd, steinbergTopDegree]
      have hge : d + 1 ≤
          r1 * ((∑ k ∈ Finset.range (d + 2), k) + (d + 1)) + r2 * ((d + 1) * (d + 3)) := by
        by_cases hr1 : 1 ≤ r1
        · have ht := Nat.mul_le_mul hr1 (Nat.le_add_left (d + 1) (∑ k ∈ Finset.range (d + 2), k))
          omega
        · have hr2 : 1 ≤ r2 := by omega
          have ht := Nat.mul_le_mul hr2 (by nlinarith : d + 1 ≤ (d + 1) * (d + 3))
          omega
      have hrat : 1 * ((∑ k ∈ Finset.range (d + 2), k) + (d + 1)) + 0 * ((d + 1) * (d + 3)) -
          (d + 1) = Nat.choose (d + 2) 2 := by
        rw [sum_range_eq_choose_two]
        omega
      exact ⟨hge, by omega, hEven_out, hrat.trans (Nat.choose_two_right (d + 2))⟩

/-! ### 6. Non-Scalar Ground Realizations (`N = 2, 3`, `q = 3, 5`) and Sharpness Counterexamples -/

/-- Non-scalar parabolic shear matrix `T = ![![1, 1], ![0, 1]] ∈ GL_2(ℚ)`. -/
noncomputable def shearGLTwoRat : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mk''
  (Matrix.of ![![(1 : ℚ), 1], ![0, 1]]) (by
    rw [Matrix.det_fin_two_of]
    norm_num)

/-- Non-scalar elliptic rotation matrix `S = ![![0, -1], ![1, 0]] ∈ GL_2(ℚ)`. -/
noncomputable def rotationGLTwoRat : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mk''
  (Matrix.of ![![(0 : ℚ), -1], ![1, 0]]) (by
    rw [Matrix.det_fin_two_of]
    norm_num)

/-- Non-scalar unipotent matrix `U_3 = ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]] ∈ GL_3(ℚ)`. -/
noncomputable def unipotentGLThreeRat : GL (Fin 3) ℚ := Matrix.GeneralLinearGroup.mk''
  (Matrix.of ![![(1 : ℚ), 1, 0], ![0, 1, 1], ![0, 0, 1]]) (by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.of_apply])

/-- Non-scalar unimodular matrix `W_3 = ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] ∈ GL_3(ℚ)`. -/
noncomputable def cyclicGLThreeRat : GL (Fin 3) ℚ := Matrix.GeneralLinearGroup.mk''
  (Matrix.of ![![(0 : ℚ), 0, 1], ![1, 0, 1], ![0, 1, 0]]) (by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.of_apply])

/-- First closed ground `ApartmentChart ℚ 2` over `shearGLTwoRat` with `swap 0 1`. -/
noncomputable def groundShearChartTwo : ApartmentChart ℚ 2 := ⟨shearGLTwoRat, Equiv.swap 0 1, 2⟩

/-- Second closed ground `ApartmentChart ℚ 2` over `rotationGLTwoRat` with `swap 0 1`. -/
noncomputable def groundRotationChartTwo : ApartmentChart ℚ 2 :=
  ⟨rotationGLTwoRat, Equiv.swap 0 1, -5⟩

/-- First closed rank-three `ApartmentChart ℚ 3` over `unipotentGLThreeRat` with 3-cycle. -/
noncomputable def groundUnipotentChartThree : ApartmentChart ℚ 3 :=
  ⟨unipotentGLThreeRat, Equiv.swap 0 1 * Equiv.swap 1 2, 3⟩

/-- Second closed rank-three `ApartmentChart ℚ 3` over `cyclicGLThreeRat` with `swap 0 2`. -/
noncomputable def groundCyclicChartThree : ApartmentChart ℚ 3 :=
  ⟨cyclicGLThreeRat, Equiv.swap 0 2, -4⟩

/-- Ground verification at `N = 2` of `shearGLTwoRat`, `rotationGLTwoRat`, and `ℚ²` charts. -/
theorem groundApartmentChartsTwo_verified :
    shearGLTwoRat ≠ rotationGLTwoRat ∧ IsTwistedApartmentChart groundShearChartTwo ∧
      IsTwistedApartmentChart groundRotationChartTwo ∧
      groundShearChartTwo ≠ groundRotationChartTwo := by
  have hgl_ne : shearGLTwoRat ≠ rotationGLTwoRat := fun h ↦ by
    have h00 := congrFun (congrFun
      (congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ)) h) 0) 0
    norm_num [shearGLTwoRat, rotationGLTwoRat, Matrix.GeneralLinearGroup.val_mk''] at h00
  have hsw_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 :=
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h) (by simp)
  have h1 : IsTwistedApartmentChart groundShearChartTwo :=
    ⟨hsw_ne, by norm_num [groundShearChartTwo], 0, 1, by simp, by
      norm_num [groundShearChartTwo, shearGLTwoRat, Matrix.GeneralLinearGroup.val_mk'']⟩
  have h2 : IsTwistedApartmentChart groundRotationChartTwo :=
    ⟨hsw_ne, by norm_num [groundRotationChartTwo], 0, 1, by simp, by
      norm_num [groundRotationChartTwo, rotationGLTwoRat, Matrix.GeneralLinearGroup.val_mk'']⟩
  refine ⟨hgl_ne, h1, h2, fun heq ↦ ?_⟩
  have hm := congrArg ApartmentChart.orientationWeight heq
  norm_num [groundShearChartTwo, groundRotationChartTwo] at hm

/-- Ground signed-weight, modular-symbol transport, and rank-three Steinberg cycle verification. -/
theorem groundChartSignedWeight_and_transport :
    unipotentGLThreeRat ≠ cyclicGLThreeRat ∧ chartSignedWeight groundShearChartTwo = -2 ∧
      glTwoChainHom shearGLTwoRat (modularSymbolTwo (originCuspTwo ℚ) (infinityCuspTwo ℚ)) ∈
        steinbergModTwo ℚ ∧
      topApartmentCycle unipotentGLThreeRat (by norm_num) ∈ steinbergMod ℚ 3 (by norm_num) := by
  have hgl3_ne : unipotentGLThreeRat ≠ cyclicGLThreeRat := fun h ↦ by
    have h00 := congrFun (congrFun
      (congrArg (fun g : GL (Fin 3) ℚ ↦ (g : Matrix (Fin 3) (Fin 3) ℚ)) h) 0) 0
    norm_num [unipotentGLThreeRat, cyclicGLThreeRat, Matrix.GeneralLinearGroup.val_mk''] at h00
  have hw : chartSignedWeight groundShearChartTwo = -2 := by
    have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
      Equiv.Perm.sign_swap (by simp : (0 : Fin 2) ≠ 1)
    simp only [chartSignedWeight, groundShearChartTwo, hsgn, Units.val_neg, Units.val_one]
    norm_num
  have hmod :=
    (glTwoChainHom_equivariance shearGLTwoRat (originCuspTwo ℚ) (infinityCuspTwo ℚ) _).2.1
      (modularSymbolTwo_cocycle_laws (originCuspTwo ℚ) (infinityCuspTwo ℚ) (infinityCuspTwo ℚ)).1
  exact ⟨hgl3_ne, hw, hmod,
    (topApartmentCycle_mem_steinbergMod unipotentGLThreeRat (by norm_num)).1⟩

/-- Ground verification at `N = 3` of twisted `ℚ³` charts and chamber plane dimension `2`. -/
theorem groundApartmentChartsThree_verified :
    FiniteDimensional ℚ (Fin 3 → ℚ) ∧ IsTwistedApartmentChart groundUnipotentChartThree ∧
      IsTwistedApartmentChart groundCyclicChartThree ∧
      Module.finrank ℚ ((chartChamber groundCyclicChartThree rfl).1 1) = 2 := by
  have hcyc_ne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 :=
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by simp [Equiv.swap_apply_def])
  have hsw02_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 :=
    fun h ↦ absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h) (by simp)
  have h3 : IsTwistedApartmentChart groundUnipotentChartThree :=
    ⟨hcyc_ne, by norm_num [groundUnipotentChartThree], 0, 1, by simp, by
      norm_num [groundUnipotentChartThree, unipotentGLThreeRat, Matrix.GeneralLinearGroup.val_mk'']⟩
  have h4 : IsTwistedApartmentChart groundCyclicChartThree :=
    ⟨hsw02_ne, by norm_num [groundCyclicChartThree], 0, 2, by simp, by
      norm_num [groundCyclicChartThree, cyclicGLThreeRat, Matrix.GeneralLinearGroup.val_mk'']⟩
  exact ⟨inferInstance, h3, h4, titsSimplex_chamber_finrank_eq (d := 1) (N := 3) rfl
    (chartChamber groundCyclicChartThree rfl) 1⟩

/-- Concrete Solomon dimension check at `q = 3` (`3`, `27`) and Borel-Serre `vcd` at `N = 2`. -/
theorem solomon_concrete_ranks_prime_three :
    FiniteDimensional ℚ (solomonSubspace ℚ (ZMod 3) 2 0 rfl) ∧
      Module.finrank ℚ (solomonSubspace ℚ (ZMod 3) 2 0 rfl) = 3 ∧
      Module.finrank ℚ (solomonSubspace ℚ (ZMod 3) 3 1 rfl) = 27 ∧
      borelSerreVcd 2 (by norm_num) 1 0 = 1 := by
  have hs23 := solomonSubspace_finrank_eq_pow_choose ℚ (ZMod 3) (by norm_num) rfl (ZMod.card 3)
    (by norm_num) (Nat.even_mul_pred_self 2)
  have hs33 := solomonSubspace_finrank_eq_pow_choose ℚ (ZMod 3) (by norm_num) rfl (ZMod.card 3)
    (by norm_num) (Nat.even_mul_pred_self 3)
  exact ⟨hs23.1, hs23.2.2.2.trans (by norm_num), hs33.2.2.2.trans (by norm_num),
    by norm_num [borelSerreVcd, Finset.sum_range_succ]⟩

/-- Concrete Solomon dimension check at `q = 5` (`5`, `125`) and Borel-Serre `vcd` at `N = 3`. -/
theorem solomon_concrete_ranks_prime_five :
    FiniteDimensional ℚ (solomonSubspace ℚ (ZMod 5) 3 1 rfl) ∧
      Module.finrank ℚ (solomonSubspace ℚ (ZMod 5) 2 0 rfl) = 5 ∧
      Module.finrank ℚ (solomonSubspace ℚ (ZMod 5) 3 1 rfl) = 125 ∧
      borelSerreVcd 3 (by norm_num) 1 0 = 3 := by
  have hs25 := solomonSubspace_finrank_eq_pow_choose ℚ (ZMod 5) (by norm_num) rfl (ZMod.card 5)
    (by norm_num) (Nat.even_mul_pred_self 2)
  have hs35 := solomonSubspace_finrank_eq_pow_choose ℚ (ZMod 5) (by norm_num) rfl (ZMod.card 5)
    (by norm_num) (Nat.even_mul_pred_self 3)
  exact ⟨hs35.1, hs25.2.2.2.trans (by norm_num), hs35.2.2.2.trans (by norm_num),
    by norm_num [borelSerreVcd, Finset.sum_range_succ]⟩

/-- **Sharpness Counterexample (a) — Rank-One Degeneracy (`N = 1`, `V = K`)**. -/
theorem sharpness_rank_one_no_proper_subspace (K : Type*) [Field K] :
    (∀ W : Submodule K K, W = ⊥ ∨ W = ⊤) ∧ ¬ ∃ W : Submodule K K, IsProperSubspace W := by
  have hall : ∀ W : Submodule K K, W = ⊥ ∨ W = ⊤ := fun W ↦ by
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff W).mp hW
      refine Or.inr ((Submodule.eq_top_iff').mpr (fun y ↦ ?_))
      have hy : y = (y * x⁻¹) • x := by
        simp only [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
      exact hy ▸ W.smul_mem (y * x⁻¹) hx_mem
  refine ⟨hall, fun ⟨W, hbot, htop⟩ ↦ ?_⟩
  rcases hall W with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

/-- Singular rank-one `2 × 2` rational matrix `![![1, 1], ![1, 1]]` of determinant `0`. -/
def singularOnesMatrixTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(1 : ℚ), 1], ![1, 1]]

/-- **Sharpness Counterexample (b) — Singular Frame Collapses Apartment Distinctness**. -/
theorem sharpness_singular_frame_apartment_collapse :
    singularOnesMatrixTwo.det = 0 ∧
      framePermSubspace singularOnesMatrixTwo (1 : Equiv.Perm (Fin 2)) 1 =
        framePermSubspace singularOnesMatrixTwo (Equiv.swap 0 1) 1 ∧
      (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
        Finsupp.single (framePermSubspace singularOnesMatrixTwo σ 1) (1 : ℤ)) = 0 := by
  have hdet : singularOnesMatrixTwo.det = 0 := by
    rw [singularOnesMatrixTwo, Matrix.det_fin_two_of]
    norm_num
  have hentry : ∀ i j : Fin 2, singularOnesMatrixTwo i j = 1 := fun i j ↦ by
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have hconst : ∀ σ : Equiv.Perm (Fin 2), singularOnesMatrixTwo.submatrix (fun x ↦ x) σ =
      singularOnesMatrixTwo.submatrix (fun x ↦ x) (1 : Equiv.Perm (Fin 2)) := fun σ ↦ by
    ext i j
    rw [Matrix.submatrix_apply, hentry, Matrix.submatrix_apply, hentry]
  have hline : ∀ σ : Equiv.Perm (Fin 2), framePermSubspace singularOnesMatrixTwo σ 1 =
      framePermSubspace singularOnesMatrixTwo (1 : Equiv.Perm (Fin 2)) 1 := fun σ ↦ by
    rw [framePermSubspace, framePermSubspace, hconst σ]
  refine ⟨hdet, (hline (Equiv.swap 0 1)).symm, ?_⟩
  simp_rw [hline]
  rw [← Finset.sum_smul, sum_sign_fin_two, zero_smul]

/-- Base `0`-simplex `[E_1] : TitsSimplex ℚ 3 0` spanned by the first coordinate line of `ℚ³`. -/
def baseLineSimplexRatThree : TitsSimplex ℚ 3 0 := mkZeroTitsSimplex (stdPrefixSubspace ℚ 3 1)
    ((finrank_and_proper_stdPrefixSubspace (by norm_num)).2 (by norm_num) (by norm_num))

/-- **Sharpness Counterexample (c) — Unreduced vs Reduced Degree-Zero Augmentation Defect**. -/
theorem sharpness_unreduced_h0_rank_one_defect :
    LinearMap.range (titsBoundary ℚ 3 0) = steinbergCycles ℚ 3 0 ∧
      titsAugmentation ℚ 3 (Finsupp.single baseLineSimplexRatThree 1) = 1 ∧
      Finsupp.single baseLineSimplexRatThree 1 ∉ LinearMap.range (titsBoundary ℚ 3 0) ∧
      LinearMap.range (titsBoundary ℚ 3 0) ≠ ⊤ := by
  have hexact := reducedH0_exact_of_three_le ℚ (N := 3) (by norm_num)
  have haug1 := titsAugmentation_single baseLineSimplexRatThree 1
  have hnot_mem : Finsupp.single baseLineSimplexRatThree 1 ∉
      LinearMap.range (titsBoundary ℚ 3 0) := fun hmem ↦ by
    rw [hexact] at hmem
    have hz : titsAugmentation ℚ 3 (Finsupp.single baseLineSimplexRatThree 1) = 0 := hmem
    omega
  exact ⟨hexact, haug1, hnot_mem, fun htop ↦ hnot_mem (htop ▸ Submodule.mem_top)⟩
end Algebra.KTheory.SteinbergModGln
end
