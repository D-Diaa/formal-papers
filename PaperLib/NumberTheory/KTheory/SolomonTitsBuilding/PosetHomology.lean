module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

/-!
# Ordered Poset Homology, Conical Contraction, and Apartment Cycles

Following Quillen (1973, §2, Theorem 2), Borel–Serre (1973, §8), and Weibel (*The K-Book*,
Ch. IV.8–9 & V.8), this module constructs the canonical ordered poset chain complex, its bijection
with cells of the order complex and Tits building, the Steinberg module `St_n(F)` with its
functorial `GL`-representations, the prism contracting chain homotopy for conical posets, and
signed apartment fundamental cycles and classes with their `GL`-, Weyl-, and unit-scaling
symmetries under standard Lean axioms (`\label{def:stb-poset-chain-complex}` through
`\label{thm:stb-apartment-symmetries}`).
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

universe u v

/-! ### 1. Poset chain complex, order-complex cell bijection, and reduced homology -/

/-- A strictly increasing `q`-chain (`q`-simplex) in a preordered type `P`
(`\label{def:stb-poset-chain-complex}`). -/
@[ext]
structure ChainSimplex (P : Type u) [Preorder P] (q : ℕ) : Type u where
  /-- Underlying vertex map `Fin (q + 1) → P`. -/
  toFun : Fin (q + 1) → P
  /-- Strict monotonicity of the chain. -/
  strictMono' : StrictMono toFun

namespace ChainSimplex

section Preorder
variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q]

instance instCoeFun (q : ℕ) : CoeFun (ChainSimplex P q) (fun _ ↦ Fin (q + 1) → P) := ⟨toFun⟩

/-- Codimension-one face `∂_j c` of a `(q + 1)`-simplex (`\label{def:stb-poset-chain-complex}`). -/
def face {q : ℕ} (c : ChainSimplex P (q + 1)) (j : Fin (q + 2)) : ChainSimplex P q :=
  ⟨c.toFun ∘ j.succAbove, c.strictMono'.comp (Fin.strictMono_succAbove j)⟩

@[simp]
theorem face_apply {q : ℕ} (c : ChainSimplex P (q + 1)) (j : Fin (q + 2)) (i : Fin (q + 1)) :
    c.face j i = c (j.succAbove i) := rfl

theorem face_face {q : ℕ} (c : ChainSimplex P (q + 2)) {i j : Fin (q + 2)} (hij : i ≤ j) :
    (c.face j.succ).face i = (c.face i.castSucc).face j := by
  refine ChainSimplex.ext (funext fun k ↦ congrArg c.toFun (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  have hij' : i.val ≤ j.val := hij
  split_ifs
  all_goals simp only [Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

/-- Pushforward of a `q`-simplex along a strictly monotone map. -/
def mapStrictMono {q : ℕ} {f : P → Q} (hf : StrictMono f) (c : ChainSimplex P q) :
    ChainSimplex Q q := ⟨f ∘ c.toFun, hf.comp c.strictMono'⟩

@[simp]
theorem mapStrictMono_apply {q : ℕ} {f : P → Q} (hf : StrictMono f) (c : ChainSimplex P q)
    (i : Fin (q + 1)) : c.mapStrictMono hf i = f (c i) := rfl

@[simp]
theorem face_mapStrictMono {q : ℕ} {f : P → Q} (hf : StrictMono f)
    (c : ChainSimplex P (q + 1)) (j : Fin (q + 2)) :
    (c.mapStrictMono hf).face j = (c.face j).mapStrictMono hf := rfl

end Preorder

theorem face_injective {P : Type u} [PartialOrder P] {q : ℕ} (c : ChainSimplex P (q + 1)) :
    Function.Injective c.face := by
  have hlt_case : ∀ {a b : Fin (q + 2)}, a < b → c.face a ≠ c.face b := by
    intro a b hab heq
    let k : Fin (q + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    have hk : c (a.succAbove k) = c (b.succAbove k) := congrArg (fun d ↦ d k) heq
    have ha : a.succAbove k = k.succ := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, k, lt_irrefl, ↓reduceIte]
    have hb : b.succAbove k = k.castSucc := by
      have hkb : k.castSucc < b := hab
      simp only [Fin.succAbove, hkb, ↓reduceIte]
    rw [ha, hb] at hk
    exact (ne_of_gt (c.strictMono' Fin.castSucc_lt_succ)) hk
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hlt_case hlt)
  · rfl
  · exact absurd hij.symm (hlt_case hgt)

end ChainSimplex

/-- Explicit bijection between `q`-chains of `P` and `q`-cells of `orderComplex P`
(`\label{prop:stb-chain-complex-and-cells}`). -/
noncomputable def chainSimplexRealizationCellEquiv (P : Type u) [PartialOrder P] (q : ℕ) :
    ChainSimplex P q ≃
      AbstractSimplicialComplex.RealizationCell
        (TauCeti.AbstractSimplicialComplex.orderComplex P) q := by
  classical
  refine Equiv.ofBijective (fun c ↦ ⟨⟨Finset.univ.image c.toFun, ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
    refine ⟨⟨c 0, Finset.mem_image_of_mem c.toFun (Finset.mem_univ 0)⟩, fun x hx y hy _ ↦ ?_⟩
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    exact (le_total i j).imp (fun h ↦ c.strictMono'.monotone h) (fun h ↦ c.strictMono'.monotone h)
  · rw [Finset.card_image_of_injective _ c.strictMono'.injective, Finset.card_fin]
  · intro c₁ c₂ heq
    have himg : Finset.univ.image c₁.toFun = Finset.univ.image c₂.toFun :=
      congrArg (fun d ↦ d.1.1) heq
    suffices h : ∀ n : ℕ, (hn : n < q + 1) → c₁ ⟨n, hn⟩ = c₂ ⟨n, hn⟩ from
      ChainSimplex.ext (funext fun i ↦ h i.val i.isLt)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let idx : Fin (q + 1) := ⟨n, hn⟩
      rcases Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem c₁.toFun (Finset.mem_univ idx))
        with ⟨j, -, hj⟩
      rcases Finset.mem_image.mp
          (himg.symm ▸ Finset.mem_image_of_mem c₂.toFun (Finset.mem_univ idx)) with ⟨j', -, hj'⟩
      have hkj : idx ≤ j := by
        by_contra hlt
        rw [not_le] at hlt
        exact lt_irrefl _ (hj ▸ ih j.val hlt j.isLt ▸ c₁.strictMono' hlt)
      have hkj' : idx ≤ j' := by
        by_contra hlt
        rw [not_le] at hlt
        exact lt_irrefl _ (hj' ▸ (ih j'.val hlt j'.isLt).symm ▸ c₂.strictMono' hlt)
      exact le_antisymm (hj' ▸ c₁.strictMono'.monotone hkj') (hj ▸ c₂.strictMono'.monotone hkj)
  · intro d
    suffices h : ∀ (m : ℕ) (σ : Finset P), IsChain (· ≤ ·) (↑σ : Set P) → σ.card = m + 1 →
        ∃ c : ChainSimplex P m, Finset.univ.image c.toFun = σ by
      obtain ⟨c, hc⟩ :=
        h q d.1.1 (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp d.1.2).2 d.2
      exact ⟨c, AbstractSimplicialComplex.RealizationCell.ext hc⟩
    intro m
    induction m with
    | zero =>
      intro σ _ hcard
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨⟨fun _ ↦ x, fun _ _ hij ↦ absurd hij (by omega)⟩, ?_⟩
      ext y
      simp
    | succ m ih =>
      intro σ hchain hcard
      have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
      have hexmax : ∃ a ∈ σ, ∀ b ∈ σ, b ≤ a := by
        clear hcard
        induction hne using Finset.Nonempty.cons_induction with
        | singleton x =>
          exact ⟨x, Finset.mem_singleton_self x, fun b hb ↦ (Finset.mem_singleton.mp hb).le⟩
        | cons x s _ _ ihs =>
          obtain ⟨a, ha, hamax⟩ := ihs (hchain.mono fun _ hz ↦ Finset.mem_cons.mpr (Or.inr hz))
          rcases hchain.total (Finset.mem_cons_self x s) (Finset.mem_cons.mpr (Or.inr ha)) with
            hxa | hax
          · exact ⟨a, Finset.mem_cons.mpr (Or.inr ha), fun b hb ↦
              (Finset.mem_cons.mp hb).elim (fun h ↦ h ▸ hxa) (hamax b)⟩
          · exact ⟨x, Finset.mem_cons_self x s, fun b hb ↦
              (Finset.mem_cons.mp hb).elim (fun h ↦ h.le) fun hbs ↦ (hamax b hbs).trans hax⟩
      obtain ⟨a, ha, hamax⟩ := hexmax
      obtain ⟨c', hc'⟩ := ih (σ.erase a) (hchain.mono fun _ hz ↦ Finset.mem_of_mem_erase hz) (by
        rw [Finset.card_erase_of_mem ha, hcard]
        rfl)
      have hf : StrictMono (Fin.snoc c'.toFun a) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact c'.strictMono' Fin.castSucc_lt_succ
        · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          have hmem : c' (Fin.last m) ∈ σ.erase a :=
            hc' ▸ Finset.mem_image_of_mem c'.toFun (Finset.mem_univ (Fin.last m))
          exact lt_of_le_of_ne (hamax _ (Finset.mem_of_mem_erase hmem)) (Finset.mem_erase.mp hmem).1
      refine ⟨⟨Fin.snoc c'.toFun a, hf⟩, ?_⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc] at hi
          exact hi ▸ Finset.mem_of_mem_erase
            (hc' ▸ Finset.mem_image_of_mem c'.toFun (Finset.mem_univ k))
        · simp only [Fin.snoc_last] at hi
          exact hi ▸ ha
      · rcases eq_or_ne z a with rfl | hza
        · exact ⟨Fin.last (m + 1), Fin.snoc_last _ _⟩
        · rcases Finset.mem_image.mp (hc' ▸ Finset.mem_erase.mpr ⟨hza, hz⟩) with ⟨k, -, rfl⟩
          exact ⟨k.castSucc, Fin.snoc_castSucc _ _ _⟩

/-- Canonical bijection between `q`-chains in `ProperSubspace F V` and `q`-cells of
`titsBuilding F V` (`\label{prop:stb-chain-complex-and-cells}`). -/
noncomputable def titsBuildingCellEquiv (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (q : ℕ) :
    ChainSimplex (ProperSubspace F V) q ≃
      AbstractSimplicialComplex.RealizationCell (titsBuilding F V) q := by
  rw [titsBuilding_def]
  exact chainSimplexRealizationCellEquiv (ProperSubspace F V) q

/-- Free `ℤ`-module of `q`-chains on `P` (`\label{def:stb-poset-chain-complex}`). -/
abbrev PosetChain (P : Type u) [Preorder P] (q : ℕ) : Type u := ChainSimplex P q →₀ ℤ

/-- Alternating boundary `∂_q : C_{q+1}(P; ℤ) →ₗ[ℤ] C_q(P; ℤ)`
(`\label{def:stb-poset-chain-complex}`). -/
noncomputable def posetBoundary (P : Type u) [Preorder P] (q : ℕ) :
    PosetChain P (q + 1) →ₗ[ℤ] PosetChain P q :=
  Finsupp.linearCombination ℤ (fun c : ChainSimplex P (q + 1) ↦
    ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (c.face j) 1)

@[simp]
theorem posetBoundary_single {P : Type u} [Preorder P] {q : ℕ}
    (c : ChainSimplex P (q + 1)) (a : ℤ) :
    posetBoundary P q (Finsupp.single c a) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (c.face j) a := by
  simp only [posetBoundary, Finsupp.linearCombination_single, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm a]

/-- Augmentation `ε : C_0(P; ℤ) →ₗ[ℤ] ℤ` (`\label{def:stb-poset-chain-complex}`). -/
noncomputable def posetAugmentation (P : Type u) [Preorder P] : PosetChain P 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : ChainSimplex P 0 ↦ (1 : ℤ))

@[simp]
theorem posetAugmentation_single {P : Type u} [Preorder P] (c : ChainSimplex P 0) (a : ℤ) :
    posetAugmentation P (Finsupp.single c a) = a := by simp [posetAugmentation]

/-- `∂_q ∘ ∂_{q+1} = 0` on `PosetChain P` (`\label{prop:stb-chain-complex-and-cells}`). -/
theorem posetBoundary_comp_posetBoundary (P : Type u) [Preorder P] (q : ℕ) :
    (posetBoundary P q).comp (posetBoundary P (q + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    posetBoundary_single, map_sum, map_smul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ Finsupp.single ((c.face i).face j) (1 : ℤ))
    (fun i j hij ↦ congrArg (fun d ↦ Finsupp.single d (1 : ℤ)) (c.face_face hij))

@[simp]
theorem posetBoundary_posetBoundary {P : Type u} [Preorder P] (q : ℕ)
    (z : PosetChain P (q + 2)) : posetBoundary P q (posetBoundary P (q + 1) z) = 0 :=
  LinearMap.congr_fun (posetBoundary_comp_posetBoundary P q) z

/-- `ε ∘ ∂_0 = 0` on `PosetChain P` (`\label{prop:stb-chain-complex-and-cells}`). -/
theorem posetAugmentation_comp_posetBoundary (P : Type u) [Preorder P] :
    (posetAugmentation P).comp (posetBoundary P 0) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp [Fin.sum_univ_two]

@[simp]
theorem posetAugmentation_posetBoundary {P : Type u} [Preorder P] (z : PosetChain P 1) :
    posetAugmentation P (posetBoundary P 0 z) = 0 :=
  LinearMap.congr_fun (posetAugmentation_comp_posetBoundary P) z

/-- Submodule of reduced `q`-cycles `Z_q(P) ⊆ C_q(P; ℤ)` (`\label{def:stb-poset-chain-complex}`). -/
noncomputable def posetCycles (P : Type u) [Preorder P] : (q : ℕ) → Submodule ℤ (PosetChain P q)
  | 0 => LinearMap.ker (posetAugmentation P)
  | q + 1 => LinearMap.ker (posetBoundary P q)

@[simp]
theorem mem_posetCycles_zero {P : Type u} [Preorder P] {z : PosetChain P 0} :
    z ∈ posetCycles P 0 ↔ posetAugmentation P z = 0 := Iff.rfl

@[simp]
theorem mem_posetCycles_succ {P : Type u} [Preorder P] {q : ℕ} {z : PosetChain P (q + 1)} :
    z ∈ posetCycles P (q + 1) ↔ posetBoundary P q z = 0 := Iff.rfl

/-- Submodule of `q`-boundaries `B_q(P) = im ∂_q ⊆ C_q(P; ℤ)`. -/
noncomputable def posetBoundaries (P : Type u) [Preorder P] (q : ℕ) :
    Submodule ℤ (PosetChain P q) := LinearMap.range (posetBoundary P q)

@[simp]
theorem mem_posetBoundaries_iff {P : Type u} [Preorder P] {q : ℕ} {z : PosetChain P q} :
    z ∈ posetBoundaries P q ↔ ∃ y : PosetChain P (q + 1), posetBoundary P q y = z := Iff.rfl

/-- Reduced poset homology `H̃_q(P; ℤ)` (`\label{def:stb-poset-chain-complex}`). -/
abbrev ReducedPosetHomology (P : Type u) [Preorder P] (q : ℕ) : Type u :=
  posetCycles P q ⧸ (posetBoundaries P q).comap (posetCycles P q).subtype

/-- Homology class `[z]` of a reduced `q`-cycle `z ∈ posetCycles P q`. -/
noncomputable def ReducedPosetHomology.mk {P : Type u} [Preorder P] {q : ℕ}
    (z : PosetChain P q) (hz : z ∈ posetCycles P q) : ReducedPosetHomology P q :=
  Submodule.Quotient.mk ⟨z, hz⟩

theorem ReducedPosetHomology.mk_eq_quotient_mk {P : Type u} [Preorder P] {q : ℕ}
    (z : PosetChain P q) (hz : z ∈ posetCycles P q) :
    ReducedPosetHomology.mk z hz = Submodule.Quotient.mk ⟨z, hz⟩ := rfl

theorem ReducedPosetHomology.mk_congr {P : Type u} [Preorder P] {q : ℕ}
    {z₁ z₂ : PosetChain P q} (hz₁ : z₁ ∈ posetCycles P q) (hz₂ : z₂ ∈ posetCycles P q)
    (h : z₁ = z₂) :
    ReducedPosetHomology.mk z₁ hz₁ = ReducedPosetHomology.mk z₂ hz₂ :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

theorem ReducedPosetHomology.smul_mk {P : Type u} [Preorder P] {q : ℕ} (a : ℤ)
    (z : PosetChain P q) (hz : z ∈ posetCycles P q) :
    a • ReducedPosetHomology.mk z hz =
      ReducedPosetHomology.mk (a • z) ((posetCycles P q).smul_mem a hz) := rfl

theorem ReducedPosetHomology.mk_eq_zero_iff {P : Type u} [Preorder P] {q : ℕ}
    {z : PosetChain P q} (hz : z ∈ posetCycles P q) :
    ReducedPosetHomology.mk z hz = 0 ↔ ∃ y : PosetChain P (q + 1), posetBoundary P q y = z := by
  rw [ReducedPosetHomology.mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

/-! ### 2. Functoriality on order isomorphisms, Steinberg module, and `GL`-representations -/

section Functoriality
variable {P : Type u} [Preorder P] {Q : Type v} [Preorder Q]

/-- `ℤ`-linear map on `q`-chains induced by a strictly monotone map `f : P → Q`. -/
noncomputable def posetChainMapStrictMono {f : P → Q} (hf : StrictMono f) (q : ℕ) :
    PosetChain P q →ₗ[ℤ] PosetChain Q q :=
  Finsupp.linearCombination ℤ (fun c : ChainSimplex P q ↦ Finsupp.single (c.mapStrictMono hf) 1)

@[simp]
theorem posetChainMapStrictMono_single {f : P → Q} (hf : StrictMono f) {q : ℕ}
    (c : ChainSimplex P q) (a : ℤ) :
    posetChainMapStrictMono hf q (Finsupp.single c a) = Finsupp.single (c.mapStrictMono hf) a := by
  simp [posetChainMapStrictMono]

theorem posetBoundary_comp_posetChainMapStrictMono {f : P → Q} (hf : StrictMono f) (q : ℕ) :
    (posetBoundary Q q).comp (posetChainMapStrictMono hf (q + 1)) =
      (posetChainMapStrictMono hf q).comp (posetBoundary P q) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp [map_sum]

theorem posetAugmentation_comp_posetChainMapStrictMono {f : P → Q} (hf : StrictMono f) :
    (posetAugmentation Q).comp (posetChainMapStrictMono hf 0) = posetAugmentation P := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp

theorem posetChainMapStrictMono_mem_cycles {f : P → Q} (hf : StrictMono f) {q : ℕ}
    {z : PosetChain P q} (hz : z ∈ posetCycles P q) :
    posetChainMapStrictMono hf q z ∈ posetCycles Q q := by
  rcases q with _ | q
  · rw [mem_posetCycles_zero] at hz ⊢
    simpa [hz] using LinearMap.congr_fun (posetAugmentation_comp_posetChainMapStrictMono hf) z
  · rw [mem_posetCycles_succ] at hz ⊢
    have hc := LinearMap.congr_fun (posetBoundary_comp_posetChainMapStrictMono hf q) z
    change posetBoundary Q q (posetChainMapStrictMono hf (q + 1) z) = 0
    rw [show posetBoundary Q q (posetChainMapStrictMono hf (q + 1) z) =
        posetChainMapStrictMono hf q (posetBoundary P q z) from hc, hz, map_zero]

/-- `ℤ`-linear map on `ReducedPosetHomology` induced by a strictly monotone map `f : P → Q`. -/
noncomputable def reducedHomologyMapStrictMono {f : P → Q} (hf : StrictMono f) (q : ℕ) :
    ReducedPosetHomology P q →ₗ[ℤ] ReducedPosetHomology Q q :=
  Submodule.mapQ ((posetBoundaries P q).comap (posetCycles P q).subtype)
    ((posetBoundaries Q q).comap (posetCycles Q q).subtype)
    ((posetChainMapStrictMono hf q).restrict fun _ hz ↦ posetChainMapStrictMono_mem_cycles hf hz)
    (by
      rintro ⟨z, hz⟩ hmem
      rw [Submodule.mem_comap] at hmem ⊢
      rcases hmem with ⟨y, rfl⟩
      exact ⟨posetChainMapStrictMono hf (q + 1) y,
        LinearMap.congr_fun (posetBoundary_comp_posetChainMapStrictMono hf q) y⟩)

@[simp]
theorem reducedHomologyMapStrictMono_mk {f : P → Q} (hf : StrictMono f) {q : ℕ}
    (z : PosetChain P q) (hz : z ∈ posetCycles P q) :
    reducedHomologyMapStrictMono hf q (ReducedPosetHomology.mk z hz) =
      ReducedPosetHomology.mk (posetChainMapStrictMono hf q z)
        (posetChainMapStrictMono_mem_cycles hf hz) := rfl

@[simp]
theorem reducedHomologyMapStrictMono_id (q : ℕ) :
    reducedHomologyMapStrictMono (strictMono_id : StrictMono (id : P → P)) q = LinearMap.id := by
  ext ⟨z, hz⟩
  have hid : posetChainMapStrictMono (strictMono_id : StrictMono (id : P → P)) q =
      LinearMap.id := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      posetChainMapStrictMono_single, LinearMap.id_apply]
    rfl
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hid z))

theorem reducedHomologyMapStrictMono_comp {R : Type*} [Preorder R] {f : P → Q} {g : Q → R}
    (hf : StrictMono f) (hg : StrictMono g) (q : ℕ) :
    reducedHomologyMapStrictMono (hg.comp hf) q =
      (reducedHomologyMapStrictMono hg q).comp (reducedHomologyMapStrictMono hf q) := by
  ext ⟨z, hz⟩
  have hcomp : posetChainMapStrictMono (hg.comp hf) q =
      (posetChainMapStrictMono hg q).comp (posetChainMapStrictMono hf q) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      posetChainMapStrictMono_single]
    rfl
  exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hcomp z))

/-- `ℤ`-linear equivalence on `ReducedPosetHomology` induced by `e : P ≃o Q`. -/
noncomputable def reducedHomologyOrderIso (e : P ≃o Q) (q : ℕ) :
    ReducedPosetHomology P q ≃ₗ[ℤ] ReducedPosetHomology Q q :=
  LinearEquiv.ofLinearMap (reducedHomologyMapStrictMono e.strictMono q)
    (reducedHomologyMapStrictMono e.symm.strictMono q)
    (by
      rw [← reducedHomologyMapStrictMono_comp]
      convert reducedHomologyMapStrictMono_id (P := Q) q
      exact funext e.apply_symm_apply)
    (by
      rw [← reducedHomologyMapStrictMono_comp]
      convert reducedHomologyMapStrictMono_id (P := P) q
      exact funext e.symm_apply_apply)

end Functoriality

/-- The Steinberg module `St(V, n)`: `H̃_{n-2}(T(V); ℤ)` for `n ≥ 2` and `ULift ℤ` for `n = 1`
(`\label{def:stb-poset-chain-complex}`). -/
def SteinbergModule (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] : ℕ → Type v
  | 0 => ReducedPosetHomology (ProperSubspace F V) 0
  | 1 => ULift.{v} ℤ
  | d + 2 => ReducedPosetHomology (ProperSubspace F V) d

/-- Standard Steinberg module `St_n(F) := St(F^n, n)` (`\label{def:stb-poset-chain-complex}`). -/
abbrev SteinbergModuleStd (F : Type u) [DivisionRing F] (n : ℕ) : Type u :=
  SteinbergModule F (Fin n → F) n

namespace SteinbergModule
variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]

noncomputable instance instAddCommGroup : (n : ℕ) → AddCommGroup (SteinbergModule F V n)
  | 0 => inferInstanceAs (AddCommGroup (ReducedPosetHomology (ProperSubspace F V) 0))
  | 1 => ULift.addCommGroup
  | d + 2 => inferInstanceAs (AddCommGroup (ReducedPosetHomology (ProperSubspace F V) d))

noncomputable instance instModuleInt : (n : ℕ) → Module ℤ (SteinbergModule F V n)
  | 0 => inferInstanceAs (Module ℤ (ReducedPosetHomology (ProperSubspace F V) 0))
  | 1 => ULift.module'
  | d + 2 => inferInstanceAs (Module ℤ (ReducedPosetHomology (ProperSubspace F V) d))

/-- Canonical identification `St(V, 1) ≃ₗ[ℤ] ULift ℤ`. -/
noncomputable def equivULiftOne : SteinbergModule F V 1 ≃ₗ[ℤ] ULift.{v} ℤ := LinearEquiv.refl ℤ _

/-- Canonical identification `St(V, 0) ≃ₗ[ℤ] H̃_0(ProperSubspace F V; ℤ)`. -/
noncomputable def equivZero :
    SteinbergModule F V 0 ≃ₗ[ℤ] ReducedPosetHomology (ProperSubspace F V) 0 :=
  LinearEquiv.refl ℤ _

/-- Canonical identification `St(V, n) ≃ₗ[ℤ] H̃_{n-2}(ProperSubspace F V; ℤ)` for `2 ≤ n`. -/
noncomputable def equivReducedHomology {n : ℕ} (hn : 2 ≤ n) :
    SteinbergModule F V n ≃ₗ[ℤ] ReducedPosetHomology (ProperSubspace F V) (n - 2) :=
  match n, hn with | _ + 2, _ => LinearEquiv.refl ℤ _

end SteinbergModule

section GLAction
variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]

/-- Pushforward of a proper nonzero subspace along an `F`-linear equivalence. -/
def properSubspaceMap {W' : Type*} [AddCommGroup W'] [Module F W'] (g : V ≃ₗ[F] W')
    (W : ProperSubspace F V) : ProperSubspace F W' :=
  ⟨W.1.map (g : V →ₗ[F] W'), by
    refine ⟨fun hbot ↦ W.ne_bot (eq_bot_iff.mpr fun x hx ↦ ?_),
      fun htop ↦ W.ne_top (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have hxg : g x ∈ (⊥ : Submodule F W') := hbot ▸ Submodule.mem_map_of_mem hx
      exact (g.map_eq_zero_iff.mp ((Submodule.mem_bot F).mp hxg)) ▸ Submodule.zero_mem ⊥
    · rcases Submodule.mem_map.mp (htop ▸ Submodule.mem_top : g x ∈ _) with ⟨z, hz, hgz⟩
      exact g.injective hgz ▸ hz⟩

/-- Order isomorphism of `ProperSubspace` induced by `g : V ≃ₗ[F] W'`
(`\label{prop:stb-chain-complex-and-cells}`). -/
def properSubspaceOrderIso {W' : Type*} [AddCommGroup W'] [Module F W'] (g : V ≃ₗ[F] W') :
    ProperSubspace F V ≃o ProperSubspace F W' where
  toFun := properSubspaceMap g
  invFun := properSubspaceMap g.symm
  left_inv W := ProperSubspace.ext (by
    change (W.1.map (g : V →ₗ[F] W')).map (g.symm : W' →ₗ[F] V) = W.1
    rw [← Submodule.map_comp, g.symm_comp, Submodule.map_id])
  right_inv U := ProperSubspace.ext (by
    change (U.1.map (g.symm : W' →ₗ[F] V)).map (g : V →ₗ[F] W') = U.1
    rw [← Submodule.map_comp, g.comp_symm, Submodule.map_id])
  map_rel_iff' := by
    intro W₁ W₂
    refine ⟨fun hle x hx ↦ ?_, fun hle ↦ Submodule.map_mono hle⟩
    rcases Submodule.mem_map.mp (hle (Submodule.mem_map_of_mem hx)) with ⟨z, hz, hgz⟩
    rwa [← g.injective hgz]

@[simp]
theorem properSubspaceOrderIso_toSubmodule {W' : Type*} [AddCommGroup W'] [Module F W']
    (g : V ≃ₗ[F] W') (W : ProperSubspace F V) :
    (properSubspaceOrderIso g W).toSubmodule = W.toSubmodule.map (g : V →ₗ[F] W') := rfl

/-- `ℤ`-linear automorphism of `SteinbergModule F V n` induced by `g : V ≃ₗ[F] V`. -/
noncomputable def steinbergAutomorphism :
    (n : ℕ) → (V ≃ₗ[F] V) → (SteinbergModule F V n ≃ₗ[ℤ] SteinbergModule F V n)
  | 0, g => reducedHomologyOrderIso (properSubspaceOrderIso g) 0
  | 1, _ => LinearEquiv.refl ℤ (ULift.{v} ℤ)
  | d + 2, g => reducedHomologyOrderIso (properSubspaceOrderIso g) d

end GLAction

/-- Group representation `(V ≃ₗ[F] V) →* Module.End ℤ (SteinbergModule F V n)`
(`\label{prop:stb-chain-complex-and-cells}`). -/
noncomputable def steinbergLinearRep (F : Type u) [DivisionRing F] (V : Type v)
    [AddCommGroup V] [Module F V] (n : ℕ) :
    (V ≃ₗ[F] V) →* Module.End ℤ (SteinbergModule F V n) where
  toFun g := (steinbergAutomorphism n g).toLinearMap
  map_one' := by
    have hid : ∀ q : ℕ, reducedHomologyMapStrictMono
        (properSubspaceOrderIso (1 : V ≃ₗ[F] V)).strictMono q = LinearMap.id := fun q ↦ by
      have hfun : (properSubspaceOrderIso (1 : V ≃ₗ[F] V) :
          ProperSubspace F V → ProperSubspace F V) = id :=
        funext fun W ↦ ProperSubspace.ext (Submodule.map_id W.1)
      convert reducedHomologyMapStrictMono_id (P := ProperSubspace F V) q
    match n with | 0 => exact hid 0 | 1 => rfl | d + 2 => exact hid d
  map_mul' g₁ g₂ := by
    have hmul : ∀ q : ℕ, reducedHomologyMapStrictMono
        (properSubspaceOrderIso (g₁ * g₂)).strictMono q =
        (reducedHomologyMapStrictMono (properSubspaceOrderIso g₁).strictMono q).comp
          (reducedHomologyMapStrictMono (properSubspaceOrderIso g₂).strictMono q) := fun q ↦ by
      rw [← reducedHomologyMapStrictMono_comp]
      have hfun : (properSubspaceOrderIso (g₁ * g₂) :
          ProperSubspace F V → ProperSubspace F V) =
          properSubspaceOrderIso g₁ ∘ properSubspaceOrderIso g₂ :=
        funext fun W ↦ ProperSubspace.ext (Submodule.map_comp _ _ W.1)
      congr 1
    match n with | 0 => exact hmul 0 | 1 => rfl | d + 2 => exact hmul d

noncomputable instance instDistribMulActionLinearEquiv (F : Type u) [DivisionRing F]
    (V : Type v) [AddCommGroup V] [Module F V] (n : ℕ) :
    DistribMulAction (V ≃ₗ[F] V) (SteinbergModule F V n) where
  smul g x := steinbergLinearRep F V n g x
  one_smul x := LinearMap.congr_fun (map_one (steinbergLinearRep F V n)) x
  mul_smul g₁ g₂ x := LinearMap.congr_fun (map_mul (steinbergLinearRep F V n) g₁ g₂) x
  smul_zero g := map_zero (steinbergLinearRep F V n g)
  smul_add g x y := map_add (steinbergLinearRep F V n g) x y

theorem smul_equivReducedHomology_symm {F : Type u} [DivisionRing F] {V : Type v}
    [AddCommGroup V] [Module F V] {n : ℕ} (hn : 2 ≤ n) (g : V ≃ₗ[F] V)
    (z : PosetChain (ProperSubspace F V) (n - 2))
    (hz : z ∈ posetCycles (ProperSubspace F V) (n - 2)) :
    g • (SteinbergModule.equivReducedHomology hn).symm (ReducedPosetHomology.mk z hz) =
      (SteinbergModule.equivReducedHomology hn).symm
        (ReducedPosetHomology.mk
          (posetChainMapStrictMono (properSubspaceOrderIso g).strictMono (n - 2) z)
          (posetChainMapStrictMono_mem_cycles (properSubspaceOrderIso g).strictMono hz)) := by
  match n, hn with | _ + 2, _ => rfl

/-- Left `F`-linear equivalence `v ↦ v ᵥ* g⁻¹` on `Fin n → F` associated to `g ∈ GL_n(F)`. -/
def glStdLinearEquiv {F : Type u} [DivisionRing F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun v := Matrix.vecMul v (↑g⁻¹ : Matrix (Fin n) (Fin n) F)
  invFun v := Matrix.vecMul v (↑g : Matrix (Fin n) (Fin n) F)
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    exact Matrix.smul_vecMul c x _
  left_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, g.inv_mul, Matrix.vecMul_one]
  right_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, g.mul_inv, Matrix.vecMul_one]

/-- Left `F`-linear row action `v ↦ v ᵥ* g⁻¹` of `GL_n(F)` over any division ring `F`
(`\label{prop:stb-chain-complex-and-cells}`). -/
def glStdToLinearEquiv (F : Type u) [DivisionRing F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F →* ((Fin n → F) ≃ₗ[F] (Fin n → F)) where
  toFun := glStdLinearEquiv
  map_one' := LinearEquiv.ext fun v ↦ funext fun i ↦ by simp [glStdLinearEquiv]
  map_mul' g₁ g₂ := LinearEquiv.ext fun v ↦ funext fun i ↦ by
    change Matrix.vecMul v (↑(g₁ * g₂)⁻¹ : Matrix (Fin n) (Fin n) F) i =
      Matrix.vecMul (Matrix.vecMul v (↑g₂⁻¹ : Matrix (Fin n) (Fin n) F))
        (↑g₁⁻¹ : Matrix (Fin n) (Fin n) F) i
    rw [mul_inv_rev, Units.val_mul, Matrix.vecMul_vecMul]

/-- Functorial `ℤ`-linear representation of `GL_n(F)` on `SteinbergModuleStd F n`
(`\label{prop:stb-chain-complex-and-cells}`). -/
noncomputable def steinbergStdRepresentation (F : Type u) [DivisionRing F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F →* Module.End ℤ (SteinbergModuleStd F n) :=
  (steinbergLinearRep F (Fin n → F) n).comp (glStdToLinearEquiv F n)

noncomputable instance instDistribMulActionGLStd (F : Type u) [DivisionRing F] (n : ℕ) :
    DistribMulAction (Matrix.GeneralLinearGroup (Fin n) F) (SteinbergModule F (Fin n → F) n) where
  smul g x := steinbergStdRepresentation F n g x
  one_smul x := LinearMap.congr_fun (map_one (steinbergStdRepresentation F n)) x
  mul_smul g₁ g₂ x := LinearMap.congr_fun (map_mul (steinbergStdRepresentation F n) g₁ g₂) x
  smul_zero g := map_zero (steinbergStdRepresentation F n g)
  smul_add g x y := map_add (steinbergStdRepresentation F n g) x y

/-! ### 3. Normalized monotone chains, prism homotopy, and conical poset contraction -/

section ConicalContraction
variable {Q : Type u} [PartialOrder Q]

/-- Normalized `m`-chain `[t]` if `t` is strictly monotone, and `0` if degenerate. -/
noncomputable def normChain {m : ℕ} (t : Fin (m + 1) → Q) : PosetChain Q m := by
  classical exact if ht : StrictMono t then Finsupp.single ⟨t, ht⟩ 1 else 0

@[simp]
theorem normChain_of_strictMono {m : ℕ} {t : Fin (m + 1) → Q} (ht : StrictMono t) :
    normChain t = Finsupp.single ⟨t, ht⟩ 1 := by simp [normChain, ht]

@[simp]
theorem normChain_of_not_strictMono {m : ℕ} {t : Fin (m + 1) → Q} (ht : ¬ StrictMono t) :
    normChain t = 0 := by simp [normChain, ht]

theorem posetBoundary_normChain_of_monotone {m : ℕ} {t : Fin (m + 2) → Q} (hmono : Monotone t) :
    posetBoundary Q m (normChain t) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • normChain (t ∘ j.succAbove) := by
  classical
  by_cases hstrict : StrictMono t
  · rw [normChain_of_strictMono hstrict, posetBoundary_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [normChain_of_strictMono (hstrict.comp (Fin.strictMono_succAbove j))]
    rfl
  · rw [normChain_of_not_strictMono hstrict, map_zero]
    have hnot : ∃ k : Fin (m + 1), ¬ t k.castSucc < t k.succ := by
      by_contra hall
      push Not at hall
      exact hstrict (Fin.strictMono_iff_lt_succ.mpr hall)
    rcases hnot with ⟨k, hk_not_lt⟩
    have hkeq : t k.castSucc = t k.succ :=
      (lt_or_eq_of_le (hmono (le_of_lt Fin.castSucc_lt_succ))).resolve_left hk_not_lt
    have hk_ne : k.castSucc ≠ k.succ := ne_of_lt Fin.castSucc_lt_succ
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (m + 2))))]
    · rw [Finset.sum_pair hk_ne]
      have hfun : t ∘ k.castSucc.succAbove = t ∘ k.succ.succAbove := by
        funext i
        simp only [Function.comp_apply, Fin.succAbove]
        rcases lt_trichotomy i k with hik | rfl | hki
        · have h1 : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hik
          have h2 : i.castSucc < k.succ := lt_trans h1 Fin.castSucc_lt_succ
          simp only [h1, h2, ↓reduceIte]
        · simp only [lt_irrefl, Fin.castSucc_lt_succ, ↓reduceIte, hkeq]
        · have hki' : k.val < i.val := hki
          have h1 : ¬ i.castSucc < k.castSucc := by
            simp only [Fin.lt_def, Fin.val_castSucc]
            omega
          have h2 : ¬ i.castSucc < k.succ := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            omega
          simp only [h1, h2, ↓reduceIte]
      rw [hfun, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg, mul_one, neg_smul,
        add_neg_cancel]
    · intro j _ hjnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      have hnsm : ¬ StrictMono (t ∘ j.succAbove) := by
        intro hsm
        obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq (Ne.symm hjnot.1)
        obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq (Ne.symm hjnot.2)
        have heq : (t ∘ j.succAbove) i₁ = (t ∘ j.succAbove) i₂ := by
          simp only [Function.comp_apply, hi₁, hi₂, hkeq]
        exact hk_ne (hi₁ ▸ hi₂ ▸ congrArg j.succAbove (hsm.injective heq))
      rw [normChain_of_not_strictMono hnsm, smul_zero]

/-- `ℤ`-linear map on `q`-chains induced via `normChain` by a monotone map `g : Q →o Q`. -/
noncomputable def posetChainMapOrderHom (g : Q →o Q) (q : ℕ) :
    PosetChain Q q →ₗ[ℤ] PosetChain Q q :=
  Finsupp.linearCombination ℤ (fun c : ChainSimplex Q q ↦ normChain (g ∘ c.toFun))

@[simp]
theorem posetChainMapOrderHom_single (g : Q →o Q) {q : ℕ} (c : ChainSimplex Q q) (a : ℤ) :
    posetChainMapOrderHom g q (Finsupp.single c a) = a • normChain (g ∘ c.toFun) := by
  simp [posetChainMapOrderHom]

@[simp]
theorem posetChainMapOrderHom_id (q : ℕ) :
    posetChainMapOrderHom (OrderHom.id : Q →o Q) q = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    posetChainMapOrderHom_single, one_smul, LinearMap.id_apply]
  exact normChain_of_strictMono c.strictMono'

@[simp]
theorem posetChainMapOrderHom_const_succ (q₀ : Q) (q : ℕ) :
    posetChainMapOrderHom (OrderHom.const Q q₀) (q + 1) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    posetChainMapOrderHom_single, one_smul, LinearMap.zero_apply]
  exact normChain_of_not_strictMono fun hsm ↦ lt_irrefl q₀ (hsm (Fin.zero_lt_one (n := q)))

theorem posetChainMapOrderHom_const_zero (q₀ : Q) (z : PosetChain Q 0) :
    posetChainMapOrderHom (OrderHom.const Q q₀) 0 z =
      Finsupp.single ⟨fun _ ↦ q₀, fun _ _ h ↦ absurd h (by omega)⟩ (posetAugmentation Q z) := by
  let v₀ : ChainSimplex Q 0 := ⟨fun _ ↦ q₀, fun _ _ h ↦ absurd h (by omega)⟩
  have hmap : posetChainMapOrderHom (OrderHom.const Q q₀) 0 =
      (Finsupp.lsingle v₀).comp (posetAugmentation Q) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      posetChainMapOrderHom_single, one_smul, posetAugmentation_single]
    exact normChain_of_strictMono v₀.strictMono'
  exact LinearMap.congr_fun hmap z

/-- Simplicial `(q + 1)`-prism tuple `(g₁(c_0), ..., g₁(c_i), g₂(c_i), ..., g₂(c_q))`. -/
def prismTuple {q : ℕ} (g₁ g₂ : Q → Q) (c : Fin (q + 1) → Q) (i : Fin (q + 1)) :
    Fin (q + 2) → Q :=
  fun k ↦ if hk : k.val ≤ i.val then g₁ (c ⟨k.val, Nat.lt_of_le_of_lt hk i.isLt⟩)
    else g₂ (c ⟨k.val - 1, by omega⟩)

theorem monotone_prismTuple {q : ℕ} {g₁ g₂ : Q →o Q} (hle : ∀ x, g₁ x ≤ g₂ x)
    {c : Fin (q + 1) → Q} (hc : Monotone c) (i : Fin (q + 1)) :
    Monotone (prismTuple g₁ g₂ c i) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  simp only [prismTuple]
  split_ifs with ha hb
  · exact g₁.monotone (hc (show (⟨a.val, _⟩ : Fin (q + 1)) ≤ ⟨b.val, _⟩ from hab'))
  · exact (g₁.monotone (hc (show (⟨a.val, _⟩ : Fin (q + 1)) ≤ i from ha))).trans
      ((hle (c i)).trans (g₂.monotone (hc (show i ≤ ⟨b.val - 1, _⟩ by
        change i.val ≤ b.val - 1
        omega))))
  · exfalso
    omega
  · exact g₂.monotone (hc (show (⟨a.val - 1, _⟩ : Fin (q + 1)) ≤ ⟨b.val - 1, _⟩ by
      change a.val - 1 ≤ b.val - 1
      omega))

/-- Simplicial prism homotopy `h_q(g₁, g₂) : C_q(Q; ℤ) →ₗ[ℤ] C_{q+1}(Q; ℤ)`
(`\label{lem:stb-conical-contraction}`). -/
noncomputable def prismHomotopy (g₁ g₂ : Q →o Q) (q : ℕ) :
    PosetChain Q q →ₗ[ℤ] PosetChain Q (q + 1) :=
  Finsupp.linearCombination ℤ (fun c : ChainSimplex Q q ↦
    ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • normChain (prismTuple g₁ g₂ c.toFun i))

@[simp]
theorem prismHomotopy_single (g₁ g₂ : Q →o Q) {q : ℕ} (c : ChainSimplex Q q) (a : ℤ) :
    prismHomotopy g₁ g₂ q (Finsupp.single c a) =
      a • ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • normChain (prismTuple g₁ g₂ c.toFun i) := by
  rw [prismHomotopy, Finsupp.linearCombination_single]

theorem posetBoundary_prismHomotopy_zero {g₁ g₂ : Q →o Q} (hle : ∀ x, g₁ x ≤ g₂ x)
    (z : PosetChain Q 0) :
    posetBoundary Q 0 (prismHomotopy g₁ g₂ 0 z) =
      posetChainMapOrderHom g₂ 0 z - posetChainMapOrderHom g₁ 0 z := by
  have heq : (posetBoundary Q 0).comp (prismHomotopy g₁ g₂ 0) =
      posetChainMapOrderHom g₂ 0 - posetChainMapOrderHom g₁ 0 := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      prismHomotopy_single, one_smul, LinearMap.sub_apply, posetChainMapOrderHom_single]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [posetBoundary_normChain_of_monotone (monotone_prismTuple hle c.strictMono'.monotone 0),
      Fin.sum_univ_two]
    have hf0 : prismTuple g₁ g₂ c.toFun 0 ∘ (0 : Fin 2).succAbove = g₂ ∘ c.toFun := by
      funext k
      obtain rfl : k = 0 := Fin.eq_zero k
      rfl
    have hf1 : prismTuple g₁ g₂ c.toFun 0 ∘ (1 : Fin 2).succAbove = g₁ ∘ c.toFun := by
      funext k
      obtain rfl : k = 0 := Fin.eq_zero k
      rfl
    rw [hf0, hf1]
    simp [sub_eq_add_neg]
  exact LinearMap.congr_fun heq z

theorem posetBoundary_prismHomotopy_succ {g₁ g₂ : Q →o Q} (hle : ∀ x, g₁ x ≤ g₂ x)
    (q : ℕ) (z : PosetChain Q (q + 1)) :
    posetBoundary Q (q + 1) (prismHomotopy g₁ g₂ (q + 1) z) +
        prismHomotopy g₁ g₂ q (posetBoundary Q q z) =
      posetChainMapOrderHom g₂ (q + 1) z - posetChainMapOrderHom g₁ (q + 1) z := by
  have heq : (posetBoundary Q (q + 1)).comp (prismHomotopy g₁ g₂ (q + 1)) +
      (prismHomotopy g₁ g₂ q).comp (posetBoundary Q q) =
      posetChainMapOrderHom g₂ (q + 1) - posetChainMapOrderHom g₁ (q + 1) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, prismHomotopy_single, one_smul, map_sum, map_smul,
      posetBoundary_single, LinearMap.sub_apply, posetChainMapOrderHom_single]
    have hbd : ∀ i : Fin (q + 2),
        posetBoundary Q (q + 1) (normChain (prismTuple g₁ g₂ c.toFun i)) =
          ∑ j : Fin (q + 3), (-1 : ℤ) ^ (j : ℕ) •
            normChain (prismTuple g₁ g₂ c.toFun i ∘ j.succAbove) :=
      fun i ↦ posetBoundary_normChain_of_monotone (monotone_prismTuple hle c.strictMono'.monotone i)
    simp_rw [hbd, Finset.smul_sum, smul_smul, ← pow_add]
    let term : Fin (q + 2) × Fin (q + 3) → PosetChain Q (q + 1) := fun ij ↦
      (-1 : ℤ) ^ (ij.1.val + ij.2.val) • normChain (prismTuple g₁ g₂ c.toFun ij.1 ∘ ij.2.succAbove)
    have hsplit : ∀ i : Fin (q + 2), ∑ j : Fin (q + 3), term (i, j) =
        (term (i, i.castSucc) + term (i, i.succ)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) ↦ j ≠ i.castSucc ∧ j ≠ i.succ),
            term (i, j) := by
      intro i
      have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i.succ⟩)]
      refine (add_assoc (term (i, i.castSucc)) (term (i, i.succ)) _).symm.trans ?_
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [and_comm]
    change (∑ i : Fin (q + 2), ∑ j : Fin (q + 3), term (i, j)) + _ = _
    simp_rw [hsplit, Finset.sum_add_distrib]
    let S_off : Finset (Fin (q + 2) × Fin (q + 3)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun ij ↦ ¬ (ij.2.val = ij.1.val ∨ ij.2.val = ij.1.val + 1)
    have hoff_fib : (∑ x : Fin (q + 2),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) ↦ j ≠ x.castSucc ∧ j ≠ x.succ),
          term (x, j)) = ∑ ij ∈ S_off, term ij := by
      dsimp only [S_off]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : (j ≠ i.castSucc ∧ j ≠ i.succ) ↔ ¬ (j.val = i.val ∨ j.val = i.val + 1) := by
        simp [Fin.ext_iff, not_or]
      simp [hiff]
    have hoff_eq : ∑ ij ∈ S_off, term ij =
        - ∑ r : Fin (q + 2), ∑ k : Fin (q + 1),
          (-1 : ℤ) ^ (r.val + k.val) • normChain (prismTuple g₁ g₂ (c.face r).toFun k) := by
      rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun rk _ ↦ if rk.1.val ≤ rk.2.val
        then (rk.2.succ, rk.1.castSucc) else (rk.2.castSucc, rk.1.succ)) ?_ ?_ ?_ ?_
      · rintro ⟨r, k⟩ _
        simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        split_ifs
        all_goals simp only [Fin.val_castSucc, Fin.val_succ]
        all_goals omega
      · rintro ⟨r₁, k₁⟩ _ ⟨r₂, k₂⟩ _ heq
        dsimp only at heq
        split_ifs at heq
        · simp only [Prod.mk.injEq, Fin.succ_inj, Fin.castSucc_inj] at heq
          exact Prod.ext heq.2 heq.1
        · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at heq
          omega
        · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at heq
          omega
        · simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at heq
          exact Prod.ext heq.2 heq.1
      · rintro ⟨i, j⟩ hij
        simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
        by_cases hji : j.val < i.val
        · refine ⟨(⟨j.val, by omega⟩, ⟨i.val - 1, by omega⟩), by simp, ?_⟩
          have hrk : j.val ≤ i.val - 1 := by omega
          simp only [hrk, ↓reduceIte]
          refine Prod.ext (Fin.ext ?_) rfl
          simp only [Fin.val_succ]
          omega
        · refine ⟨(⟨j.val - 1, by omega⟩, ⟨i.val, by omega⟩), by simp, ?_⟩
          have hrk : ¬ j.val - 1 ≤ i.val := by omega
          simp only [hrk, ↓reduceIte]
          refine Prod.ext rfl (Fin.ext ?_)
          simp only [Fin.val_succ]
          omega
      · rintro ⟨r, k⟩ _
        dsimp only [term]
        split_ifs with hrk
        · have htuple : prismTuple g₁ g₂ c.toFun k.succ ∘ r.castSucc.succAbove =
              prismTuple g₁ g₂ (c.face r).toFun k := by
            funext m
            simp only [Function.comp_apply, prismTuple, ChainSimplex.face_apply, Fin.succAbove,
              Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            by_cases hmr : m.val < r.val
            · have hm1 : m.val ≤ k.val := Nat.le_trans (le_of_lt hmr) hrk
              have hm2 : m.val ≤ k.val + 1 := by omega
              simp [hmr, hm2, hm1]
            · simp only [hmr, ↓reduceIte, Fin.val_succ]
              by_cases hmk : m.val ≤ k.val
              · have hm2 : m.val + 1 ≤ k.val + 1 := by omega
                simp [hm2, hmk]
              · have hm2 : ¬ m.val + 1 ≤ k.val + 1 := by omega
                have hmr2 : ¬ m.val - 1 < r.val := by omega
                simp only [hm2, hmk, ↓reduceDIte, hmr2, ↓reduceIte]
                refine congrArg (g₂ ∘ c.toFun) (Fin.ext ?_)
                simp only [Fin.val_succ]
                omega
          rw [htuple, Fin.val_succ, Fin.val_castSucc,
            show k.val + 1 + r.val = (r.val + k.val) + 1 by omega, pow_succ, mul_neg, mul_one,
            neg_smul]
        · have htuple : prismTuple g₁ g₂ c.toFun k.castSucc ∘ r.succ.succAbove =
              prismTuple g₁ g₂ (c.face r).toFun k := by
            funext m
            simp only [Function.comp_apply, prismTuple, ChainSimplex.face_apply, Fin.succAbove,
              Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            by_cases hmk : m.val ≤ k.val
            · have hmr : m.val < r.val + 1 := by omega
              have hmr0 : m.val < r.val := by omega
              simp [hmr, hmk, hmr0]
            · simp only [hmk, ↓reduceDIte]
              by_cases hmr1 : m.val < r.val + 1
              · have hmr0 : m.val - 1 < r.val := by omega
                simp [hmr1, hmk, hmr0]
              · have hmk2 : ¬ m.val + 1 ≤ k.val := by omega
                have hmr0 : ¬ m.val - 1 < r.val := by omega
                simp only [hmr1, ↓reduceIte, Fin.val_succ, hmk2, ↓reduceDIte, hmr0]
                refine congrArg (g₂ ∘ c.toFun) (Fin.ext ?_)
                simp only [Fin.val_succ]
                omega
          rw [htuple, Fin.val_castSucc, Fin.val_succ,
            show k.val + (r.val + 1) = (r.val + k.val) + 1 by omega, pow_succ, mul_neg, mul_one,
            neg_smul]
    have hdiag_eq :
        (∑ i : Fin (q + 2), term (i, i.castSucc)) + (∑ i : Fin (q + 2), term (i, i.succ)) =
          normChain (g₂ ∘ c.toFun) - normChain (g₁ ∘ c.toFun) := by
      rw [Fin.sum_univ_succ (f := fun i : Fin (q + 2) ↦ term (i, i.castSucc)),
        Fin.sum_univ_castSucc (f := fun i : Fin (q + 2) ↦ term (i, i.succ))]
      have hmid : ∀ m : Fin (q + 1),
          term (m.succ, m.succ.castSucc) + term (m.castSucc, m.castSucc.succ) = 0 := by
        intro m
        dsimp only [term]
        have hfun : prismTuple g₁ g₂ c.toFun m.succ ∘ m.succ.castSucc.succAbove =
            prismTuple g₁ g₂ c.toFun m.castSucc ∘ m.castSucc.succ.succAbove := by
          funext k
          simp only [Function.comp_apply, prismTuple, Fin.succAbove, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ]
          by_cases hkm : k.val ≤ m.val
          · have hk1 : k.val < m.val + 1 := by omega
            have hk2 : k.val ≤ m.val + 1 := by omega
            simp [hkm, hk1, hk2]
          · have hk1 : ¬ k.val < m.val + 1 := by omega
            have hk2 : ¬ k.val + 1 ≤ m.val + 1 := by omega
            have hk3 : ¬ k.val + 1 ≤ m.val := by omega
            simp [hk1, hk2, hk3]
        simp only [hfun, Fin.val_succ, Fin.val_castSucc]
        have hp1 : (-1 : ℤ) ^ (m.val + 1 + (m.val + 1)) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hp2 : (-1 : ℤ) ^ (m.val + (m.val + 1)) = -1 := by
          rw [show m.val + (m.val + 1) = 2 * m.val + 1 by omega, pow_succ, pow_mul, neg_one_sq,
            one_pow, one_mul]
        rw [hp1, hp2, one_smul, neg_one_smul, add_neg_cancel]
      have hsum_mid : (∑ m : Fin (q + 1), term (m.succ, m.succ.castSucc)) +
          (∑ m : Fin (q + 1), term (m.castSucc, m.castSucc.succ)) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun m _ ↦ hmid m
      have h0 : term (0, (0 : Fin (q + 2)).castSucc) = normChain (g₂ ∘ c.toFun) := by
        dsimp only [term]
        simp only [Fin.val_zero, Fin.val_castSucc, add_zero, pow_zero, one_smul]
        refine congrArg normChain (funext fun k ↦ ?_)
        simp only [Function.comp_apply, prismTuple, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
          Fin.val_zero, not_lt_zero, ↓reduceIte, Fin.val_succ]
        have hk : ¬ k.val + 1 ≤ 0 := by omega
        simp [hk]
      have hlast : term (Fin.last (q + 1), (Fin.last (q + 1)).succ) =
          - normChain (g₁ ∘ c.toFun) := by
        dsimp only [term]
        simp only [Fin.val_last, Fin.val_succ]
        have hp : (-1 : ℤ) ^ (q + 1 + (q + 1 + 1)) = -1 := by
          rw [show q + 1 + (q + 1 + 1) = 2 * (q + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
            one_pow, one_mul]
        rw [hp, neg_one_smul]
        refine congrArg (fun f ↦ - normChain f) (funext fun k ↦ ?_)
        simp only [Function.comp_apply, prismTuple, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ, Fin.val_last]
        have hk1 : k.val < q + 1 + 1 := k.isLt
        have hk2 : k.val ≤ q + 1 := by omega
        simp [hk1, hk2]
      rw [h0, hlast, ← sub_eq_zero]
      rw [show (normChain (g₂ ∘ c.toFun) + ∑ i : Fin (q + 1), term (i.succ, i.succ.castSucc)) +
          ((∑ i : Fin (q + 1), term (i.castSucc, i.castSucc.succ)) + -normChain (g₁ ∘ c.toFun)) -
          (normChain (g₂ ∘ c.toFun) - normChain (g₁ ∘ c.toFun)) =
          (∑ i : Fin (q + 1), term (i.succ, i.succ.castSucc)) +
            ∑ i : Fin (q + 1), term (i.castSucc, i.castSucc.succ) by abel]
      exact hsum_mid
    rw [hdiag_eq, hoff_fib, hoff_eq]
    abel
  exact LinearMap.congr_fun heq z

/-- Contracting chain homotopy `H_q := h_q(const_{q₀}, f) - h_q(id, f)` on a conical poset
(`\label{lem:stb-conical-contraction}`). -/
noncomputable def conicalChainHomotopy (q₀ : Q) (f : Q →o Q) (q : ℕ) :
    PosetChain Q q →ₗ[ℤ] PosetChain Q (q + 1) :=
  prismHomotopy (OrderHom.const Q q₀) f q - prismHomotopy OrderHom.id f q

/-- Conical poset contraction: if `∀ x, x ≤ f x ∧ q₀ ≤ f x`, then `ReducedPosetHomology Q q`
vanishes (`Subsingleton`) in every degree `q : ℕ` (`\label{lem:stb-conical-contraction}`). -/
theorem subsingleton_reducedPosetHomology_of_conical (q₀ : Q) (f : Q →o Q)
    (hf : ∀ x : Q, x ≤ f x ∧ q₀ ≤ f x) (q : ℕ) :
    Subsingleton (ReducedPosetHomology Q q) := by
  refine Subsingleton.intro fun a b ↦ ?_
  rw [← sub_eq_zero]
  obtain ⟨⟨z, hz⟩, heq⟩ := Submodule.Quotient.mk_surjective _ (a - b)
  rw [← heq, ← ReducedPosetHomology.mk, ReducedPosetHomology.mk_eq_zero_iff]
  rcases q with _ | q
  · rw [mem_posetCycles_zero] at hz
    refine ⟨conicalChainHomotopy q₀ f 0 z, ?_⟩
    simp only [conicalChainHomotopy, LinearMap.sub_apply, map_sub]
    rw [posetBoundary_prismHomotopy_zero (fun x ↦ (hf x).2) z,
      posetBoundary_prismHomotopy_zero (fun x ↦ (hf x).1) z,
      posetChainMapOrderHom_const_zero q₀ z, posetChainMapOrderHom_id, hz,
      Finsupp.single_zero, LinearMap.id_apply]
    abel
  · rw [mem_posetCycles_succ] at hz
    refine ⟨conicalChainHomotopy q₀ f (q + 1) z, ?_⟩
    have h1 := posetBoundary_prismHomotopy_succ (g₁ := OrderHom.const Q q₀) (g₂ := f)
      (fun x ↦ (hf x).2) q z
    have h2 := posetBoundary_prismHomotopy_succ (g₁ := OrderHom.id) (g₂ := f)
      (fun x ↦ (hf x).1) q z
    rw [posetChainMapOrderHom_const_succ, LinearMap.zero_apply, sub_zero, hz, map_zero,
      add_zero] at h1
    rw [posetChainMapOrderHom_id, LinearMap.id_apply, hz, map_zero, add_zero] at h2
    simp only [conicalChainHomotopy, LinearMap.sub_apply, map_sub, h1, h2]
    abel

end ConicalContraction

/-! ### 4. Apartment fundamental cycles and `GL` / Weyl / diagonal symmetries -/

section Apartments
variable {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]

theorem properSubspace_toSubmodule_eq (W : ProperSubspace F V) : W.toSubmodule = W.1 := rfl

theorem basisSpanSubspace_eq_span {n : ℕ} (b : Module.Basis (Fin n) F V) (I : Finset (Fin n)) :
    basisSpanSubspace b I = Submodule.span F (b '' (I : Set (Fin n))) := rfl

theorem finrank_basisSpanSubspace_card {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) :
    Module.finrank F (basisSpanSubspace b I) = I.card := by
  have hli : LinearIndependent F (fun i : I ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrng : Set.range (fun i : I ↦ b i.1) = b '' (I : Set (Fin n)) := by
    ext x
    simp
  rw [basisSpanSubspace_eq_span, ← hrng, finrank_span_eq_card hli, Fintype.card_coe]

/-- Proper nonzero coordinate subspace `span_F {b i | i ∈ I}` for `0 < I.card < n`. -/
noncomputable def basisSpanProperSubspace {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) (h0 : 0 < I.card) (hlt : I.card < n) : ProperSubspace F V :=
  ⟨basisSpanSubspace b I, by
    have hfr := finrank_basisSpanSubspace_card b I
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · rw [hbot, finrank_bot] at hfr
      omega
    · rw [htop, finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin] at hfr
      omega⟩

@[simp]
theorem basisSpanProperSubspace_toSubmodule {n : ℕ} (b : Module.Basis (Fin n) F V)
    (I : Finset (Fin n)) (h0 : 0 < I.card) (hlt : I.card < n) :
    (basisSpanProperSubspace b I h0 hlt).toSubmodule = basisSpanSubspace b I := rfl

/-- Permuted prefix `{σ r | r.val ≤ m} ⊆ Fin n`. -/
def prefixFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun r : Fin n ↦ r.val ≤ m).map σ.toEmbedding

@[simp]
theorem mem_prefixFinset_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n) :
    x ∈ prefixFinset σ m ↔ ∃ r : Fin n, r.val ≤ m ∧ σ r = x := by
  simp only [prefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]

theorem card_prefixFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n) :
    (prefixFinset σ m).card = m + 1 := by
  rw [prefixFinset, Finset.card_map]
  have hcard : (Finset.univ.filter fun r : Fin n ↦ r.val ≤ m).card =
      (Finset.univ : Finset (Fin (m + 1))).card :=
    Finset.card_bij
      (fun r hr ↦ ⟨r.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ i.isLt⟩, rfl⟩)
  rw [hcard, Finset.card_fin]

/-- Permuted coordinate `(n - 2)`-simplex `Δ(b, σ)` of `ProperSubspace F V` for `2 ≤ n`
(`\label{def:stb-apartment-cycles}`). -/
noncomputable def basisFlagSimplex {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V)
    (σ : Equiv.Perm (Fin n)) : ChainSimplex (ProperSubspace F V) (n - 2) where
  toFun k := basisSpanProperSubspace b (prefixFinset σ k.val)
    (by
      rw [card_prefixFinset σ (by omega)]
      omega)
    (by
      rw [card_prefixFinset σ (by omega)]
      omega)
  strictMono' i j hij := by
    have hij' : i.val < j.val := hij
    have hsub : prefixFinset σ i.val ⊆ prefixFinset σ j.val := by
      intro x hx
      simp only [prefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      rcases hx with ⟨r, hr, rfl⟩
      exact ⟨r, by omega, rfl⟩
    refine lt_of_le_of_ne (ProperSubspace.le_iff.mpr (basisSpanSubspace_mono b hsub)) fun heq ↦ ?_
    have hsub_eq : basisSpanSubspace b (prefixFinset σ i.val) =
        basisSpanSubspace b (prefixFinset σ j.val) := congrArg ProperSubspace.toSubmodule heq
    have hcard : (prefixFinset σ i.val).card = (prefixFinset σ j.val).card := by
      rw [← finrank_basisSpanSubspace_card b, ← finrank_basisSpanSubspace_card b, hsub_eq]
    rw [card_prefixFinset σ (by omega), card_prefixFinset σ (by omega)] at hcard
    omega

@[simp]
theorem basisFlagSimplex_toSubmodule {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V)
    (σ : Equiv.Perm (Fin n)) (k : Fin ((n - 2) + 1)) :
    (basisFlagSimplex hn b σ k).toSubmodule = basisSpanSubspace b (prefixFinset σ k.val) := rfl

/-- Signed apartment `(n - 2)`-chain `η(b) = ∑_{σ ∈ S_n} sign(σ) • [Δ(b, σ)]`
(`\label{def:stb-apartment-cycles}`). -/
noncomputable def apartmentCycle {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V) :
    PosetChain (ProperSubspace F V) (n - 2) :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • Finsupp.single (basisFlagSimplex hn b σ) 1

theorem apartmentCycle_eq_sum {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V) :
    apartmentCycle hn b =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • Finsupp.single (basisFlagSimplex hn b σ) 1 := rfl

theorem sum_perm_sign_smul_eq_zero {M : Type*} [AddCommGroup M] [NoZeroSMulDivisors ℤ M]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (Φ : Equiv.Perm (Fin n) → M)
    (hΦ : ∀ σ : Equiv.Perm (Fin n), Φ (σ * Equiv.swap i j) = Φ σ) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • Φ σ) = 0 := by
  let S : M := ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • Φ σ
  have hS : S = -S := calc
    S = ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign (σ * Equiv.swap i j) : ℤ) • Φ (σ * Equiv.swap i j) :=
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
        (fun τ ↦ (Equiv.Perm.sign τ : ℤ) • Φ τ)).symm
    _ = ∑ σ : Equiv.Perm (Fin n), -((Equiv.Perm.sign σ : ℤ) • Φ σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hΦ σ, map_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one, neg_smul]
    _ = -S := Finset.sum_neg_distrib (f := fun σ ↦ (Equiv.Perm.sign σ : ℤ) • Φ σ)
  have htwo : (2 : ℤ) • S = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hS
  exact (smul_eq_zero.mp htwo).resolve_left (by decide)

/-- `∂_d (η(b)) = 0` for `n = d + 3 ≥ 3` (`\label{thm:stb-apartment-symmetries}`). -/
theorem posetBoundary_apartmentCycle_eq_zero {d : ℕ} (b : Module.Basis (Fin (d + 3)) F V) :
    posetBoundary (ProperSubspace F V) d (apartmentCycle (by omega) b) = 0 := by
  rw [apartmentCycle, map_sum]
  simp_rw [map_smul, posetBoundary_single, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp_rw [smul_comm (Equiv.Perm.sign _ : ℤ) ((-1 : ℤ) ^ (j : ℕ)), ← Finset.smul_sum]
  let a : Fin (d + 3) := ⟨j.val, by omega⟩
  let a' : Fin (d + 3) := ⟨j.val + 1, by omega⟩
  have haa' : a ≠ a' := by simp [a, a', Fin.ext_iff]
  rw [sum_perm_sign_smul_eq_zero haa'
    (fun σ ↦ Finsupp.single ((basisFlagSimplex (by omega) b σ).face j) (1 : ℤ)) ?_, smul_zero]
  intro σ
  refine congrArg (fun c ↦ Finsupp.single c (1 : ℤ))
    (ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_))
  have hswap : ∀ {r : Fin (d + 3)},
      r.val ≤ (j.succAbove k).val → (Equiv.swap a a' r).val ≤ (j.succAbove k).val := by
    intro r hr
    by_cases hkj : k.castSucc < j
    · simp only [Fin.succAbove, hkj, ↓reduceIte, Fin.val_castSucc] at hr ⊢
      have hklt : k.val < j.val := hkj
      have hra : r ≠ a := fun h ↦ by
        subst h
        change j.val ≤ k.val at hr
        omega
      have hra' : r ≠ a' := fun h ↦ by
        subst h
        change j.val + 1 ≤ k.val at hr
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hra hra']
      exact hr
    · simp only [Fin.succAbove, hkj, ↓reduceIte, Fin.val_succ] at hr ⊢
      have hjle : j.val ≤ k.val := not_lt.mp hkj
      rcases eq_or_ne r a with rfl | hra
      · rw [Equiv.swap_apply_left]
        dsimp only [a']
        omega
      · rcases eq_or_ne r a' with rfl | hra'
        · rw [Equiv.swap_apply_right]
          dsimp only [a]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hra hra']
          exact hr
  rw [← properSubspace_toSubmodule_eq, ← properSubspace_toSubmodule_eq,
    ChainSimplex.face_apply, ChainSimplex.face_apply, basisFlagSimplex_toSubmodule,
    basisFlagSimplex_toSubmodule]
  congr 1
  ext x
  simp only [prefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
  exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨Equiv.swap a a' r, hswap hr, hrx⟩,
    fun ⟨r, hr, hrx⟩ ↦ ⟨Equiv.swap a a' r, hswap hr, by simp [hrx]⟩⟩

/-- `apartmentCycle hn b` is a reduced `(n - 2)`-cycle (`\label{thm:stb-apartment-symmetries}`). -/
theorem apartmentCycle_mem_posetCycles {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V) :
    apartmentCycle hn b ∈ posetCycles (ProperSubspace F V) (n - 2) := by
  match n, hn with
  | 2, hn =>
    change posetAugmentation (ProperSubspace F V) (apartmentCycle hn b) = 0
    rw [apartmentCycle, map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin 2),
        posetAugmentation (ProperSubspace F V)
          ((Equiv.Perm.sign σ : ℤ) • Finsupp.single (basisFlagSimplex hn b σ) 1) =
          (Equiv.Perm.sign σ : ℤ) • (1 : ℤ) := fun σ ↦ by rw [map_smul, posetAugmentation_single]
    simp_rw [hterm]
    exact sum_perm_sign_smul_eq_zero (by decide : (0 : Fin 2) ≠ 1) (fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl)
  | d + 3, _ => exact posetBoundary_apartmentCycle_eq_zero b

/-- Apartment fundamental class `[b]` in `SteinbergModule F V n`
(`\label{def:stb-apartment-cycles}`). -/
noncomputable def apartmentClass {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V) :
    SteinbergModule F V n :=
  (SteinbergModule.equivReducedHomology hn).symm
    (ReducedPosetHomology.mk (apartmentCycle hn b) (apartmentCycle_mem_posetCycles hn b))

@[simp]
theorem equivReducedHomology_apartmentClass {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V) :
    SteinbergModule.equivReducedHomology hn (apartmentClass hn b) =
      Submodule.Quotient.mk ⟨apartmentCycle hn b, apartmentCycle_mem_posetCycles hn b⟩ :=
  (SteinbergModule.equivReducedHomology hn).apply_symm_apply _

/-- `GL(V)`-equivariance: `g • [b] = [b.map g]` (`\label{thm:stb-apartment-symmetries}`). -/
theorem smul_apartmentClass {n : ℕ} (hn : 2 ≤ n) (g : V ≃ₗ[F] V) (b : Module.Basis (Fin n) F V) :
    g • apartmentClass hn b = apartmentClass hn (b.map g) := by
  have hchain : posetChainMapStrictMono (properSubspaceOrderIso g).strictMono (n - 2)
      (apartmentCycle hn b) = apartmentCycle hn (b.map g) := by
    rw [apartmentCycle, apartmentCycle, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, posetChainMapStrictMono_single]
    refine congrArg (fun c ↦ (Equiv.Perm.sign σ : ℤ) • Finsupp.single c (1 : ℤ))
      (ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_))
    rw [← properSubspace_toSubmodule_eq, ← properSubspace_toSubmodule_eq,
      ChainSimplex.mapStrictMono_apply, properSubspaceOrderIso_toSubmodule,
      basisFlagSimplex_toSubmodule, basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span,
      basisSpanSubspace_eq_span, Submodule.map_span, ← Set.image_comp]
    rfl
  rw [apartmentClass, apartmentClass, smul_equivReducedHomology_symm]
  exact congrArg (SteinbergModule.equivReducedHomology hn).symm
    (ReducedPosetHomology.mk_congr _ _ hchain)

/-- Weyl alternation: `[b.reindex σ] = sign(σ) • [b]` (`\label{thm:stb-apartment-symmetries}`). -/
theorem apartmentClass_reindex {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V)
    (σ : Equiv.Perm (Fin n)) :
    apartmentClass hn (b.reindex σ) = (Equiv.Perm.sign σ : ℤ) • apartmentClass hn b := by
  have hchain : apartmentCycle hn (b.reindex σ) =
      (Equiv.Perm.sign σ : ℤ) • apartmentCycle hn b := by
    rw [apartmentCycle, apartmentCycle, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    change (↑(Equiv.Perm.sign (σ * ρ)) : ℤ) •
      Finsupp.single (basisFlagSimplex hn (b.reindex σ) (σ * ρ)) 1 = _
    rw [map_mul, Units.val_mul, mul_smul]
    refine congrArg (fun c ↦ (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign ρ : ℤ) •
      Finsupp.single c (1 : ℤ)) (ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_))
    rw [← properSubspace_toSubmodule_eq, ← properSubspace_toSubmodule_eq,
      basisFlagSimplex_toSubmodule, basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span,
      basisSpanSubspace_eq_span]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, prefixFinset, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
    refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, hx⟩ ↦ ⟨ρ r, ⟨r, hr, rfl⟩, ?_⟩,
      fun ⟨_, ⟨r, hr, rfl⟩, hx⟩ ↦ ⟨σ (ρ r), ⟨r, hr, rfl⟩, ?_⟩⟩
    · rwa [Module.Basis.reindex_apply, Equiv.symm_apply_apply] at hx
    · rwa [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [apartmentClass, apartmentClass]
  have hmk : ReducedPosetHomology.mk (apartmentCycle hn (b.reindex σ))
      (apartmentCycle_mem_posetCycles hn (b.reindex σ)) =
      (Equiv.Perm.sign σ : ℤ) • ReducedPosetHomology.mk (apartmentCycle hn b)
        (apartmentCycle_mem_posetCycles hn b) := by
    rw [ReducedPosetHomology.smul_mk]
    exact ReducedPosetHomology.mk_congr _ _ hchain
  match n, hn with
  | _ + 2, _ => exact hmk

/-- Diagonal `Fˣ`-scaling invariance: `[b.unitsSMul u] = [b]`
(`\label{thm:stb-apartment-symmetries}`). -/
theorem apartmentClass_unitsSMul {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V)
    (u : Fin n → Fˣ) :
    apartmentClass hn (b.unitsSMul u) = apartmentClass hn b := by
  have hchain : apartmentCycle hn (b.unitsSMul u) = apartmentCycle hn b := by
    rw [apartmentCycle, apartmentCycle]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine congrArg (fun c ↦ (Equiv.Perm.sign σ : ℤ) • Finsupp.single c (1 : ℤ))
      (ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_))
    rw [← properSubspace_toSubmodule_eq, ← properSubspace_toSubmodule_eq,
      basisFlagSimplex_toSubmodule, basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span,
      basisSpanSubspace_eq_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [Module.Basis.unitsSMul_apply, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hmem : (b.unitsSMul u) i ∈
          Submodule.span F ((b.unitsSMul u) '' ↑(prefixFinset σ k.val)) :=
        Submodule.subset_span ⟨i, hi, rfl⟩
      rw [Module.Basis.unitsSMul_apply] at hmem
      have hinv := Submodule.smul_mem
        (Submodule.span F ((b.unitsSMul u) '' ↑(prefixFinset σ k.val))) (((u i)⁻¹ : Fˣ) : F) hmem
      rwa [← Units.smul_def, inv_smul_smul] at hinv
  rw [apartmentClass, apartmentClass]
  exact congrArg (SteinbergModule.equivReducedHomology hn).symm
    (ReducedPosetHomology.mk_congr _ _ hchain)

end Apartments

end NumberTheory.KTheory.SolomonTitsBuilding
