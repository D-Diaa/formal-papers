module

public import PaperLib.LinearAlgebra.Eigenspace.BidiagonalPair.Structure
public import PaperLib.Algebra.Lie.Tetrahedron.EquitableSl2

import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Sl2.Casimir
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Equitable $\mathfrak{sl}_2$ Realization and Canonical Triple Extension of Bidiagonal Pairs

Over a field $K$ of characteristic zero, this module establishes the bidirectional bridge between
reduced bidiagonal pairs/triples and parity-segregated finite-dimensional modules over
$\mathfrak{sl}_2(K)$ under standard Lean axioms:

1. **Equitable $\mathfrak{sl}_2$ realization**: on any parity-segregated finite-dimensional
   $\mathfrak{sl}_2(K)$-module $V$, the equitable generators $(X, Y, Z) = (2e - h, -2f - h, h)$
   act as a reduced bidiagonal triple (and $(X, Y)$ acts as a reduced bidiagonal pair);
   conversely, any finite-dimensional $\mathfrak{sl}_2(K)$-module on which $(X, Y, Z)$ acts as a
   reduced bidiagonal triple is parity-segregated.
2. **Bracket identity and canonical triple extension**: every reduced bidiagonal pair $(A, A')$
   over an arbitrary field satisfies $[A, A'] = 2A + 2A'$; when $\mathrm{char}(K) = 0$ and
   $\dim_K V < \infty$, defining $A''$ on the split decomposition $W_r = L_r(V) \cap L_{d-r}(V')$
   with eigenvalue $d - 2r$ extends $(A, A')$ to a reduced bidiagonal triple $(A, A', A'')$ of
   the same shape forming an equitable triple for a segregated $\mathfrak{sl}_2(K)$-module
   structure on $V$.
3. **Explicit witnesses over $\mathbb{Q}$**: positive realization on the three-dimensional
   standard module $V(2)$ and negative sharpness witness on the mixed-parity product
   $V(1) \times V(2)$.

## Main declarations

- `PaperLib.Module.End.exists_isBidiagonalTripleOrdering_equitableSl2`,
  `PaperLib.Module.End.isReducedBidiagonalTriple_equitableSl2`,
  `PaperLib.Module.End.isReducedBidiagonalTriple_equitableSl2_iff`,
  `PaperLib.Module.End.isReducedBidiagonalPair_equitableSl2`: equitable $\mathfrak{sl}_2$
  realization of reduced bidiagonal triples and pairs, and equivalence with parity segregation.
- `PaperLib.Module.End.IsReducedBidiagonalPair.lie_eq_two_smul_add`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.reduced_lie_apply_mem_left`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.reduced_lie_apply_mem_right`: equitable
  commutator identity $[A, A'] = 2A + 2A'$ and one-step evaluations over arbitrary fields and
  vector spaces.
- `PaperLib.Module.End.IsReducedBidiagonalPair.exists_isReducedBidiagonalTriple_extension`,
  `PaperLib.Module.End.IsReducedBidiagonalTriple.isSegregatedSl2_of_isEquitableTriple`:
  canonical extension of a finite-dimensional reduced bidiagonal pair $(A, A')$ to an equitable
  reduced bidiagonal triple $(A, A', A'')$ via the split decomposition.
- `PaperLib.Module.End.isReducedBidiagonalTriple_equitableSl2_sl2Std_two`,
  `PaperLib.Module.End.not_isReducedBidiagonalTriple_equitableSl2_sl2Std_one_prod_two`:
  positive and negative sharpness witnesses over $\mathbb{Q}$.

## References

- D. Funk-Neubauer, Bidiagonal pairs, the Lie algebra $\mathfrak{sl}_2$, and the quantum group
  $U_q(\mathfrak{sl}_2)$, J. Algebra Appl. 12 (2013), no. 5, 1250207, Theorem 5.10 and Lemma 6.7.
- D. Funk-Neubauer, Bidiagonal triples, Linear Algebra Appl. 521 (2017), 104--134, Theorems 4.1
  and 4.8 and Corollary 8.2.
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

section Sl2Decomposition

open LieAlgebra LieModule TauCeti

private theorem exists_hasPrimitiveVectorWith_slFinTwo {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
    [LieModule K (SpecialLinear.sl (Fin 2) K) M] [FiniteDimensional K M] [Nontrivial M] :
    ∃ (w : M) (n : ℕ),
      (isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith
        w (n : K) := by
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hsup := iSup_eigenspace_toEnd_intCast_eq_top (K := K) (M := M) t
  have hne_top : (⊤ : Submodule K M) ≠ ⊥ := top_ne_bot
  rw [← hsup] at hne_top
  have hex : ∃ z : ℤ,
      (toEnd K (SpecialLinear.sl (Fin 2) K) M
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))).eigenspace (z : K) ≠ ⊥ := by
    by_contra! hall
    exact hne_top (iSup_eq_bot.mpr hall)
  obtain ⟨z, hz⟩ := hex
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  have hlie : ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K), m⁆ = (z : K) • m := by
    simpa only [toEnd_apply_apply] using mem_eigenspace_iff.mp hm
  obtain ⟨k, P⟩ := exists_hasPrimitiveVectorWith_pow_toEnd_e t hlie hm0
  obtain ⟨n, hn⟩ := P.exists_nat
  exact ⟨_, n, hn ▸ P⟩

private theorem sl2Casimir_injective_slFinTwo {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
    [LieModule K (SpecialLinear.sl (Fin 2) K) M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) M]
    (hact : ∃ (x : SpecialLinear.sl (Fin 2) K) (v : M), ⁅x, v⁆ ≠ 0) :
    Function.Injective
      (sl2Casimir K
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
        (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M) := by
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have htop := toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K (SpecialLinear.sl (Fin 2) K) M
  obtain ⟨w, n, P⟩ := exists_hasPrimitiveVectorWith_slFinTwo (K := K) (M := M)
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨x, v, hv⟩ := hact
    exact hv (lie_eq_zero_of_hasPrimitiveVectorWith_zero htop (by simpa using P) x v)
  have hw : sl2Casimir K
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
      (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
      (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M w ≠ 0 := by
    rw [sl2Casimir_apply_of_hasPrimitiveVectorWith P]
    exact smul_ne_zero (sl2CasimirScalar_ne_zero hn) P.ne_zero
  have hker : (sl2CasimirHom t htop M).ker = ⊥ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun hcon ↦ hw ?_
    have : w ∈ (sl2CasimirHom t htop M).ker := hcon ▸ LieSubmodule.mem_top w
    simpa using this
  intro a b hab
  exact (LieModuleHom.ker_eq_bot _).1 hker (by simpa using hab)

private theorem hasInvariantOutsideIrreducible_slFinTwo.{u, v} {K : Type u} [Field K]
    [CharZero K] :
    HasInvariantOutsideIrreducible.{v} K (SpecialLinear.sl (Fin 2) K) := by
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have htop := toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  intro M _ _ _ _ _ N hN htriv hact hirr
  have hactN : ∃ (x : SpecialLinear.sl (Fin 2) K) (z : N), ⁅x, z⁆ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, m, hm⟩ := hact
    have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    refine hm (lie_eq_zero_of_lie_lie_eq_zero htop (m := m) (fun y z ↦ ?_) x)
    have hval := congrArg (Subtype.val : N → M) (hcon y ⟨⁅z, m⁆, htriv z m⟩)
    rw [LieSubmodule.coe_bracket] at hval
    simpa using hval
  have hinjN := sl2Casimir_injective_slFinTwo (K := K) (M := N) hactN
  have hinj : ∀ w : M, w ∈ N →
      sl2Casimir K
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
        (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M w = 0 → w = 0 := by
    intro w hw hw0
    have hz : (⟨w, hw⟩ : N) = 0 := by
      refine hinjN (Subtype.ext ?_)
      rw [coe_sl2Casimir_lieSubmodule]
      simpa using hw0
    exact congrArg Subtype.val hz
  have hrange : ∀ m : M,
      sl2Casimir K
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
        (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M m ∈ N := by
    intro m
    rw [sl2Casimir_apply]
    exact N.add_mem (N.add_mem (N.lie_mem (htriv _ m)) (N.lie_mem (htriv _ m)))
      (N.smul_mem _ (N.lie_mem (htriv _ m)))
  have hnotinj : ¬ Function.Injective
      (sl2Casimir K
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
        (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M) := by
    intro hi
    refine hN ((LieSubmodule.toSubmodule_inj _ _).1 ?_)
    rw [LieSubmodule.top_toSubmodule, eq_top_iff]
    intro m _
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hi m
    exact hrange w
  obtain ⟨v, hvmem, hv0⟩ := (Submodule.ne_bot_iff _).1
    (fun hc ↦ hnotinj (LinearMap.ker_eq_bot.1 hc))
  have hv : sl2Casimir K
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
      (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K))
      (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) M v = 0 := hvmem
  refine ⟨v, fun hc ↦ hv0 (hinj v hc hv), fun x ↦ ?_⟩
  refine hinj _ (htriv x v) ?_
  rw [← lie_sl2Casimir t (htop ▸ LieSubalgebra.mem_top x) v, hv, lie_zero]

private theorem exists_isInternal_sl2Std.{u, v} {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    ∃ (k : ℕ) (N : Fin k → LieSubmodule K (SpecialLinear.sl (Fin 2) K) V) (n : Fin k → ℕ),
      DirectSum.IsInternal (fun r ↦ (N r).toSubmodule) ∧
        ∀ r, Nonempty (N r ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2Std K (n r)) := by
  let L := SpecialLinear.sl (Fin 2) K
  have htop := toLieSubalgebra_isSl2Triple_single_eq_top (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let _ : ComplementedLattice (LieSubmodule K L V) :=
    ⟨fun M ↦ HasInvariantOutsideIrreducible.exists_isCompl
      (hasInvariantOutsideIrreducible_slFinTwo.{u, v} (K := K)) M⟩
  obtain ⟨k, N, hint, hirr⟩ := exists_isInternal_isIrreducible K L V
  have hex : ∀ r : Fin k, ∃ m : ℕ, Nonempty (N r ≃ₗ⁅K,L⁆ Sl2Std K m) := fun r ↦ by
    have _ := hirr r
    have : Nontrivial (N r) := LieModule.nontrivial_of_isIrreducible K L (N r)
    have := (isIrreducible_iff_of_eq_top (M := N r) htop).2 inferInstance
    obtain ⟨w, m, P⟩ := exists_hasPrimitiveVectorWith_slFinTwo (K := K) (M := N r)
    exact ⟨m, ⟨lieModuleEquivOfEqTop htop (Sl2Std.lieModuleEquiv P)⟩⟩
  choose n hn using hex
  exact ⟨k, N, n, hint, hn⟩

end Sl2Decomposition

section UnitConjugationHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma isEigenspaceOrdering_of_le {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (hθ : Function.Injective θ) (hle : ∀ i, W i ≤ A.eigenspace (θ i))
    (hne : ∀ i, W i ≠ ⊥) (hsup : ⨆ i, W i = ⊤) :
    IsEigenspaceOrdering A W θ := by
  refine ⟨hθ, fun i ↦ le_antisymm (hle i) fun x hx ↦ ?_, hne, hsup⟩
  have hsp : W i ⊔ ⨆ k ∈ {k : Fin (d + 1) | k ≠ i}, W k = ⊤ :=
    le_antisymm le_top <| hsup ▸ iSup_le fun k ↦ if hki : k = i then hki ▸ le_sup_left
      else le_sup_of_le_right (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ W k) k hki)
  rcases Submodule.mem_sup.mp (hsp ▸ Submodule.mem_top : x ∈ _) with ⟨y, hy, z, hz, hyz⟩
  have hzeig : z ∈ A.eigenspace (θ i) := by
    rw [show z = x - y by rw [← hyz]; abel]; exact Submodule.sub_mem _ hx (hle i hy)
  have hzother : z ∈ ⨆ k ∈ {k : Fin (d + 1) | k ≠ i}, A.eigenspace (θ k) :=
    (iSup₂_le fun k hk ↦ (hle k).trans
      (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ A.eigenspace (θ k)) k hk)) hz
  have hdisj : Disjoint (A.eigenspace (θ i))
      (⨆ k ∈ {k : Fin (d + 1) | k ≠ i}, A.eigenspace (θ k)) :=
    (A.eigenspaces_iSupIndep.comp hθ).disjoint_biSup (by simp)
  rwa [← hyz, Submodule.disjoint_def.mp hdisj z hzeig hzother, add_zero]

private lemma unit_inv_apply (g : (Module.End K V)ˣ) (v : V) :
    ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ((g : Module.End K V) v) = v := by
  change (((g⁻¹ * g : (Module.End K V)ˣ) : Module.End K V) v) = v
  simp

private lemma unit_apply_inv (g : (Module.End K V)ˣ) (v : V) :
    (g : Module.End K V) (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v) = v := by
  change (((g * g⁻¹ : (Module.End K V)ˣ) : Module.End K V) v) = v
  simp

private lemma subAt_map_unit {d : ℕ} (W : Fin (d + 1) → Submodule K V)
    (g : (Module.End K V)ˣ) (k : ℤ) :
    subAt (fun i ↦ (W i).map (g : Module.End K V)) k =
      (subAt W k).map (g : Module.End K V) := by
  rw [subAt_def, subAt_def]
  split_ifs
  · rfl
  · exact (Submodule.map_bot _).symm

private lemma isEigenspaceOrdering_conj_unit {A₁ A₂ : Module.End K V} {d : ℕ}
    {W₁ : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h₁ : IsEigenspaceOrdering A₁ W₁ θ) (g : (Module.End K V)ˣ)
    (hconj : (g : Module.End K V) * A₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = A₂) :
    IsEigenspaceOrdering A₂ (fun i ↦ (W₁ i).map (g : Module.End K V)) θ := by
  refine isEigenspaceOrdering_of_le h₁.1 (fun i w hw ↦ ?_) (fun i hbot ↦ ?_) ?_
  · rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    rw [mem_eigenspace_iff, ← hconj, mul_apply_eq_comp, mul_apply_eq_comp, unit_inv_apply,
      h₁.apply_mem hv, map_smul]
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h₁.2.2.1 i)
    have h0 : (g : Module.End K V) v = 0 := by
      rw [← Submodule.mem_bot (R := K), ← hbot]
      exact Submodule.mem_map_of_mem hv
    apply hv0
    rw [← unit_inv_apply g v, h0, map_zero]
  · rw [← Submodule.map_iSup, h₁.2.2.2, eq_top_iff]
    intro w _
    exact ⟨((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) w, Submodule.mem_top, unit_apply_inv g w⟩

private lemma mapsTo_succ_conj_unit {B₁ B₂ : Module.End K V} {d : ℕ}
    {W₁ : Fin (d + 1) → Submodule K V}
    (hmap : ∀ i : Fin (d + 1), (W₁ i).map B₁ ≤ W₁ i ⊔ subAt W₁ ((i : ℤ) + 1))
    (g : (Module.End K V)ˣ)
    (hB : (g : Module.End K V) * B₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = B₂)
    (i : Fin (d + 1)) :
    ((W₁ i).map (g : Module.End K V)).map B₂ ≤
      (W₁ i).map (g : Module.End K V) ⊔
        subAt (fun j ↦ (W₁ j).map (g : Module.End K V)) ((i : ℤ) + 1) := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [← hB, mul_apply_eq_comp, mul_apply_eq_comp, unit_inv_apply, subAt_map_unit,
    ← Submodule.map_sup]
  exact Submodule.mem_map_of_mem (hmap i (Submodule.mem_map_of_mem hv))

private lemma mapsTo_pred_conj_unit {B₁ B₂ : Module.End K V} {d : ℕ}
    {W₁ : Fin (d + 1) → Submodule K V}
    (hmap : ∀ i : Fin (d + 1), (W₁ i).map B₁ ≤ subAt W₁ ((i : ℤ) - 1) ⊔ W₁ i)
    (g : (Module.End K V)ˣ)
    (hB : (g : Module.End K V) * B₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = B₂)
    (i : Fin (d + 1)) :
    ((W₁ i).map (g : Module.End K V)).map B₂ ≤
      subAt (fun j ↦ (W₁ j).map (g : Module.End K V)) ((i : ℤ) - 1) ⊔
        (W₁ i).map (g : Module.End K V) := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [← hB, mul_apply_eq_comp, mul_apply_eq_comp, unit_inv_apply, subAt_map_unit,
    ← Submodule.map_sup]
  exact Submodule.mem_map_of_mem (hmap i (Submodule.mem_map_of_mem hv))

private lemma conj_unit_pow (g : (Module.End K V)ˣ) (C : Module.End K V) (s : ℕ) :
    ((g : Module.End K V) * C * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) ^ s =
      (g : Module.End K V) * C ^ s * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
  induction s with
  | zero =>
    simp only [pow_zero, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  | succ s ih =>
    rw [pow_succ', ih, pow_succ']
    calc ((g : Module.End K V) * C * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
            ((g : Module.End K V) * C ^ s * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V))
        = (g : Module.End K V) * C *
            ((((g⁻¹ * g : (Module.End K V)ˣ) : Module.End K V))) * C ^ s *
            ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
          simp only [Units.val_mul, mul_assoc]
      _ = (g : Module.End K V) * (C * C ^ s) * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
          simp [mul_assoc]

private lemma bijOn_pow_lie_conj_unit {A₁ A₂ B₁ B₂ : Module.End K V}
    {S T : Submodule K V} {s : ℕ}
    (hbij : Set.BijOn (⇑((B₁ * A₁ - A₁ * B₁) ^ s)) (S : Set V) (T : Set V))
    (g : (Module.End K V)ˣ)
    (hA : (g : Module.End K V) * A₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = A₂)
    (hB : (g : Module.End K V) * B₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = B₂) :
    Set.BijOn (⇑((B₂ * A₂ - A₂ * B₂) ^ s))
      ((S.map (g : Module.End K V)) : Set V) ((T.map (g : Module.End K V)) : Set V) := by
  have hC : B₂ * A₂ - A₂ * B₂ =
      (g : Module.End K V) * (B₁ * A₁ - A₁ * B₁) *
        ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
    rw [← hA, ← hB]
    have hgi : ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * (g : Module.End K V) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((g : Module.End K V) * B₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
            ((g : Module.End K V) * A₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) -
          ((g : Module.End K V) * A₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
            ((g : Module.End K V) * B₁ * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V))
        = (g : Module.End K V) * B₁ *
            (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * (g : Module.End K V)) * A₁ *
            ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) -
          (g : Module.End K V) * A₁ *
            (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) * (g : Module.End K V)) * B₁ *
            ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
          simp only [mul_assoc]
      _ = (g : Module.End K V) * (B₁ * A₁ - A₁ * B₁) *
            ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) := by
          rw [hgi, mul_one, mul_one]
          simp only [mul_sub, sub_mul, mul_assoc]
  rw [hC, conj_unit_pow]
  let P := (B₁ * A₁ - A₁ * B₁) ^ s
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, unit_inv_apply]
    exact Submodule.mem_map_of_mem (hbij.mapsTo hv)
  · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
    simp only [mul_apply_eq_comp, unit_inv_apply] at heq
    have hPv : P v₁ = P v₂ := by
      rw [← unit_inv_apply g (P v₁), ← unit_inv_apply g (P v₂), heq]
    rw [hbij.injOn hv₁ hv₂ hPv]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hbij.surjOn hw
    refine ⟨(g : Module.End K V) v, Submodule.mem_map_of_mem hv, ?_⟩
    rw [mul_apply_eq_comp, mul_apply_eq_comp, unit_inv_apply]

end UnitConjugationHelpers

section EquitableSl2Realization

open LieAlgebra LieModule TauCeti
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma bijOn_span_singleton_of_eq_smul {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {T : Module.End K M} {v w : M} (hw : w ≠ 0) {c : K} (hc : c ≠ 0)
    (hTv : T v = c • w) :
    Set.BijOn (⇑T) ((K ∙ v) : Set M) ((K ∙ w) : Set M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hTv, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, hTv, smul_smul] at hxy
    have h0 : (a * c - b * c) • w = 0 := by rw [sub_smul, hxy, sub_self]
    rw [mul_right_cancel₀ hc (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw))]
  · intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨(b * c⁻¹) • v, Submodule.mem_span_singleton.mpr ⟨b * c⁻¹, rfl⟩, ?_⟩
    rw [map_smul, hTv, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private lemma bijOn_bot_bot {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : Module.End K M) :
    Set.BijOn (⇑T) ((⊥ : Submodule K M) : Set M) ((⊥ : Submodule K M) : Set M) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; rw [hx, hy]
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hy
    exact ⟨0, Submodule.zero_mem _, by rw [hy, map_zero]⟩

private lemma sl2Std_bijOn_raise_lower_pow {K : Type*} [Field K] [CharZero K] (m s : ℕ) :
    Set.BijOn (⇑((Sl2Std.raise K m) ^ s))
      (((Sl2Std.diag K m).eigenspace (-(s : K))) : Set (Sl2Std K m))
      (((Sl2Std.diag K m).eigenspace (s : K)) : Set (Sl2Std K m)) ∧
    Set.BijOn (⇑((Sl2Std.lower K m) ^ s))
      (((Sl2Std.diag K m).eigenspace (s : K)) : Set (Sl2Std K m))
      (((Sl2Std.diag K m).eigenspace (-(s : K))) : Set (Sl2Std K m)) := by
  by_cases hcond : s ≤ m ∧ Even (m - s)
  · rcases hcond with ⟨hsm, q, hq⟩
    have hm : m = s + 2 * q := by omega
    let jHi : Fin (m + 1) := ⟨q, by omega⟩
    let jLo : Fin (m + 1) := ⟨q + s, by omega⟩
    have hHi_eig : (Sl2Std.diag K m).eigenspace (s : K) = K ∙ Sl2Std.basis K m jHi := by
      have heq : (s : K) = (m : K) - 2 * (jHi : ℕ) := by
        simp only [jHi, hm]; push_cast; ring
      rw [heq, Sl2Std.eigenspace_diag]
    have hLo_eig : (Sl2Std.diag K m).eigenspace (-(s : K)) = K ∙ Sl2Std.basis K m jLo := by
      have heq : -(s : K) = (m : K) - 2 * (jLo : ℕ) := by
        simp only [jLo, hm]; push_cast; ring
      rw [heq, Sl2Std.eigenspace_diag]
    rw [hLo_eig, hHi_eig]
    have hc_ne : (((q + s).descFactorial s : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left s q)).ne'
    have hraise_act : ((Sl2Std.raise K m) ^ s) (Sl2Std.basis K m jLo) =
        (((q + s).descFactorial s : ℕ) : K) • Sl2Std.basis K m jHi := by
      funext a
      rw [Sl2Std.raise_pow_apply, Sl2Std.smul_apply]
      split_ifs with ha
      · by_cases hja : a = jHi
        · subst hja
          have hidx : (⟨(jHi : ℕ) + s, by omega⟩ : Fin (m + 1)) = jLo := Fin.ext rfl
          simp [Sl2Std.basis_apply, hidx, jHi]
        · have hne : (⟨(a : ℕ) + s, by omega⟩ : Fin (m + 1)) ≠ jLo := fun h ↦ hja <| by
            have hv : (a : ℕ) + s = q + s := congrArg Fin.val h
            exact Fin.ext (by simp only [jHi]; omega)
          simp [Sl2Std.basis_apply, hja, hne]
      · have hne : a ≠ jHi := fun h ↦ ha (by subst h; simp only [jHi, hm]; omega)
        simp [Sl2Std.basis_apply, hne]
    have hlower_act : ((Sl2Std.lower K m) ^ s) (Sl2Std.basis K m jHi) =
        (((q + s).descFactorial s : ℕ) : K) • Sl2Std.basis K m jLo := by
      funext a
      rw [Sl2Std.lower_pow_apply, Sl2Std.smul_apply]
      split_ifs with ha
      · by_cases hja : a = jLo
        · subst hja
          have hsub : m - (q + s) + s = q + s := by omega
          simp [Sl2Std.basis_apply, jLo, jHi, hsub]
        · have hne : (⟨(a : ℕ) - s, by omega⟩ : Fin (m + 1)) ≠ jHi := fun h ↦ hja <| by
            have hv : (a : ℕ) - s = q := congrArg Fin.val h
            exact Fin.ext (by simp only [jLo]; omega)
          simp [Sl2Std.basis_apply, hja, hne]
      · have hne : a ≠ jLo := fun h ↦ ha (by subst h; simp only [jLo]; omega)
        simp [Sl2Std.basis_apply, hne]
    exact ⟨bijOn_span_singleton_of_eq_smul ((Sl2Std.basis K m).ne_zero jHi) hc_ne hraise_act,
      bijOn_span_singleton_of_eq_smul ((Sl2Std.basis K m).ne_zero jLo) hc_ne hlower_act⟩
  · have hHi_bot : (Sl2Std.diag K m).eigenspace (s : K) = ⊥ := by
      refine Sl2Std.eigenspace_diag_eq_bot fun j hj ↦ hcond ?_
      have hint : (s : ℤ) = (m : ℤ) - 2 * (j : ℕ) := by exact_mod_cast hj
      refine ⟨by omega, ⟨j, by omega⟩⟩
    have hLo_bot : (Sl2Std.diag K m).eigenspace (-(s : K)) = ⊥ := by
      refine Sl2Std.eigenspace_diag_eq_bot fun j hj ↦ hcond ?_
      have hint : -(s : ℤ) = (m : ℤ) - 2 * (j : ℕ) := by exact_mod_cast hj
      have _hbound := j.isLt
      refine ⟨by omega, ⟨(j : ℕ) - s, by omega⟩⟩
    rw [hLo_bot, hHi_bot]
    exact ⟨bijOn_bot_bot _, bijOn_bot_bot _⟩

private lemma summand_bijOn_pow_toEnd {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V]
    (N : LieSubmodule K (SpecialLinear.sl (Fin 2) K) V) {m : ℕ}
    (φ : N ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2Std K m) (s : ℕ) :
    let ρ := toEnd K (SpecialLinear.sl (Fin 2) K) V
    let E := ρ (slFinTwoBasis K 0)
    let F := ρ (slFinTwoBasis K 1)
    let Z := ρ (slFinTwoBasis K 2)
    Set.BijOn (⇑(E ^ s))
      ((N.toSubmodule ⊓ Z.eigenspace (-(s : K))) : Set V)
      ((N.toSubmodule ⊓ Z.eigenspace (s : K)) : Set V) ∧
    Set.BijOn (⇑(F ^ s))
      ((N.toSubmodule ⊓ Z.eigenspace (s : K)) : Set V)
      ((N.toSubmodule ⊓ Z.eigenspace (-(s : K))) : Set V) := by
  intro ρ E F Z
  have hN_pow : ∀ (x : SpecialLinear.sl (Fin 2) K) (k : ℕ) (v : V),
      v ∈ N → ((ρ x) ^ k) v ∈ N := by
    intro x k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
      exact N.lie_mem (ih v hv)
  have hφ_E : ∀ (k : ℕ) (u : N),
      φ ⟨(E ^ k) u.1, hN_pow _ k u.1 u.2⟩ = ((Sl2Std.raise K m) ^ k) (φ u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      let uk : N := ⟨(E ^ k) u.1, hN_pow _ k u.1 u.2⟩
      have hstep : (⟨(E ^ (k + 1)) u.1, hN_pow _ (k + 1) u.1 u.2⟩ : N) =
          ⁅slFinTwoBasis K 0, uk⁆ := by
        ext; simp [uk, E, ρ, pow_succ', mul_apply_eq_comp]
      have hlie : φ ⁅slFinTwoBasis K 0, uk⁆ = ⁅slFinTwoBasis K 0, φ uk⁆ := φ.map_lie _ uk
      rw [hstep, hlie, Sl2Std.lie_slFinTwoBasis_zero, ih, pow_succ', mul_apply_eq_comp]
  have hφ_F : ∀ (k : ℕ) (u : N),
      φ ⟨(F ^ k) u.1, hN_pow _ k u.1 u.2⟩ = ((Sl2Std.lower K m) ^ k) (φ u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      let uk : N := ⟨(F ^ k) u.1, hN_pow _ k u.1 u.2⟩
      have hstep : (⟨(F ^ (k + 1)) u.1, hN_pow _ (k + 1) u.1 u.2⟩ : N) =
          ⁅slFinTwoBasis K 1, uk⁆ := by
        ext; simp [uk, F, ρ, pow_succ', mul_apply_eq_comp]
      have hlie : φ ⁅slFinTwoBasis K 1, uk⁆ = ⁅slFinTwoBasis K 1, φ uk⁆ := φ.map_lie _ uk
      rw [hstep, hlie, Sl2Std.lie_slFinTwoBasis_one, ih, pow_succ', mul_apply_eq_comp]
  have hmem_eig : ∀ (μ : K) (u : N),
      u.1 ∈ Z.eigenspace μ ↔ φ u ∈ (Sl2Std.diag K m).eigenspace μ := fun μ u ↦ by
    rw [mem_eigenspace_iff, mem_eigenspace_iff]
    change ⁅slFinTwoBasis K 2, u.1⁆ = μ • u.1 ↔ Sl2Std.diag K m (φ u) = μ • φ u
    have hlie : φ ⁅slFinTwoBasis K 2, u⁆ = ⁅slFinTwoBasis K 2, φ u⁆ := φ.map_lie _ u
    rw [← Sl2Std.lie_slFinTwoBasis_two, ← hlie, ← map_smul φ]
    exact ⟨fun h ↦ congrArg φ (Subtype.ext h), fun h ↦ congrArg Subtype.val (φ.injective h)⟩
  obtain ⟨hbR, hbL⟩ := sl2Std_bijOn_raise_lower_pow (K := K) m s
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro v ⟨hvN, hvZ⟩
    refine ⟨hN_pow _ s v hvN, ?_⟩
    rw [SetLike.mem_coe, show (E ^ s) v = (⟨(E ^ s) v, hN_pow _ s v hvN⟩ : N).1 from rfl,
      hmem_eig, hφ_E s ⟨v, hvN⟩]
    exact hbR.mapsTo ((hmem_eig _ ⟨v, hvN⟩).mp hvZ)
  · rintro v₁ ⟨hv₁N, hv₁Z⟩ v₂ ⟨hv₂N, hv₂Z⟩ heq
    have hφeq : ((Sl2Std.raise K m) ^ s) (φ ⟨v₁, hv₁N⟩) =
        ((Sl2Std.raise K m) ^ s) (φ ⟨v₂, hv₂N⟩) := by
      rw [← hφ_E s ⟨v₁, hv₁N⟩, ← hφ_E s ⟨v₂, hv₂N⟩]
      exact congrArg φ (Subtype.ext heq)
    exact congrArg Subtype.val (φ.injective (hbR.injOn
      ((hmem_eig _ ⟨v₁, hv₁N⟩).mp hv₁Z) ((hmem_eig _ ⟨v₂, hv₂N⟩).mp hv₂Z) hφeq))
  · rintro w ⟨hwN, hwZ⟩
    obtain ⟨y, hy, hyw⟩ := hbR.surjOn ((hmem_eig _ ⟨w, hwN⟩).mp hwZ)
    refine ⟨(φ.symm y).1, ⟨(φ.symm y).2, (hmem_eig _ (φ.symm y)).mpr (by simpa using hy)⟩, ?_⟩
    have hval := hφ_E s (φ.symm y)
    rw [φ.apply_symm_apply, hyw] at hval
    exact congrArg Subtype.val (φ.injective hval)
  · rintro v ⟨hvN, hvZ⟩
    refine ⟨hN_pow _ s v hvN, ?_⟩
    rw [SetLike.mem_coe, show (F ^ s) v = (⟨(F ^ s) v, hN_pow _ s v hvN⟩ : N).1 from rfl,
      hmem_eig, hφ_F s ⟨v, hvN⟩]
    exact hbL.mapsTo ((hmem_eig _ ⟨v, hvN⟩).mp hvZ)
  · rintro v₁ ⟨hv₁N, hv₁Z⟩ v₂ ⟨hv₂N, hv₂Z⟩ heq
    have hφeq : ((Sl2Std.lower K m) ^ s) (φ ⟨v₁, hv₁N⟩) =
        ((Sl2Std.lower K m) ^ s) (φ ⟨v₂, hv₂N⟩) := by
      rw [← hφ_F s ⟨v₁, hv₁N⟩, ← hφ_F s ⟨v₂, hv₂N⟩]
      exact congrArg φ (Subtype.ext heq)
    exact congrArg Subtype.val (φ.injective (hbL.injOn
      ((hmem_eig _ ⟨v₁, hv₁N⟩).mp hv₁Z) ((hmem_eig _ ⟨v₂, hv₂N⟩).mp hv₂Z) hφeq))
  · rintro w ⟨hwN, hwZ⟩
    obtain ⟨y, hy, hyw⟩ := hbL.surjOn ((hmem_eig _ ⟨w, hwN⟩).mp hwZ)
    refine ⟨(φ.symm y).1, ⟨(φ.symm y).2, (hmem_eig _ (φ.symm y)).mpr (by simpa using hy)⟩, ?_⟩
    have hval := hφ_F s (φ.symm y)
    rw [φ.apply_symm_apply, hyw] at hval
    exact congrArg Subtype.val (φ.injective hval)

private lemma bijOn_eigenspace_of_isInternal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k : ℕ} {M : Fin k → Submodule K V} (hM : DirectSum.IsInternal M)
    {Z T : Module.End K V} (hZM : ∀ r, ∀ v ∈ M r, Z v ∈ M r)
    (hTM : ∀ r, ∀ v ∈ M r, T v ∈ M r) {μ₁ μ₂ : K}
    (hbij : ∀ r : Fin k,
      Set.BijOn (⇑T) ((M r ⊓ Z.eigenspace μ₁) : Set V) ((M r ⊓ Z.eigenspace μ₂) : Set V)) :
    Set.BijOn (⇑T) (Z.eigenspace μ₁ : Set V) (Z.eigenspace μ₂ : Set V) := by
  classical
  let g : (⨁ r : Fin k, ↥(M r)) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM
  have hg_sum : ∀ v : V, ∑ r : Fin k, ((g.symm v r : ↥(M r)) : V) = v := fun v ↦ by
    have h1 := g.apply_symm_apply v
    change DirectSum.coeLinearMap M (g.symm v) = v at h1
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype] at h1
    exacts [h1, fun _ ↦ rfl]
  have hcomp_eig : ∀ {μ : K} {v : V}, v ∈ Z.eigenspace μ →
      ∀ r : Fin k, ((g.symm v r : ↥(M r)) : V) ∈ M r ⊓ Z.eigenspace μ := fun {μ v} hv r ↦ by
    refine ⟨(g.symm v r).2, mem_eigenspace_iff.mpr (sub_eq_zero.mp ?_)⟩
    have hsum0 : ∑ j : Fin k,
        (Z ((g.symm v j : ↥(M j)) : V) - μ • ((g.symm v j : ↥(M j)) : V)) = 0 := by
      rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, hg_sum v,
        mem_eigenspace_iff.mp hv, sub_self]
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero M).mp hM.submodule_iSupIndep Finset.univ
      (fun j ↦ Z ((g.symm v j : ↥(M j)) : V) - μ • ((g.symm v j : ↥(M j)) : V))
      (fun j _ ↦ (M j).sub_mem (hZM j _ (g.symm v j).2) ((M j).smul_mem μ (g.symm v j).2))
      hsum0 r (Finset.mem_univ r)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [← hg_sum v, map_sum]
    exact Submodule.sum_mem _ fun r _ ↦ ((hbij r).mapsTo (hcomp_eig hv r)).2
  · intro v₁ hv₁ v₂ hv₂ heq
    suffices hv0 : v₁ - v₂ = 0 from sub_eq_zero.mp hv0
    have hv_eig : v₁ - v₂ ∈ Z.eigenspace μ₁ := Submodule.sub_mem _ hv₁ hv₂
    have hT0 : T (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
    rw [← hg_sum (v₁ - v₂)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hTr0 : T ((g.symm (v₁ - v₂) r : ↥(M r)) : V) = 0 := by
      have hsumT : ∑ j : Fin k, T ((g.symm (v₁ - v₂) j : ↥(M j)) : V) = 0 := by
        rw [← map_sum, hg_sum, hT0]
      exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero M).mp hM.submodule_iSupIndep Finset.univ
        (fun j ↦ T ((g.symm (v₁ - v₂) j : ↥(M j)) : V))
        (fun j _ ↦ hTM j _ (g.symm (v₁ - v₂) j).2) hsumT r (Finset.mem_univ r)
    exact (hbij r).injOn (hcomp_eig hv_eig r) ⟨(M r).zero_mem, (Z.eigenspace μ₁).zero_mem⟩
      (hTr0.trans (map_zero T).symm)
  · intro w hw
    choose u hu hTu using fun r : Fin k ↦ (hbij r).surjOn (hcomp_eig hw r)
    refine ⟨∑ r : Fin k, u r, Submodule.sum_mem _ fun r _ ↦ (hu r).2, ?_⟩
    rw [map_sum]
    simpa only [hTu] using hg_sum w

private lemma exists_equit_cyclic_unit {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    let ρ := toEnd K (SpecialLinear.sl (Fin 2) K) V
    let X := ρ (SpecialLinear.slFinTwoEquitX K)
    let Y := ρ (SpecialLinear.slFinTwoEquitY K)
    let Z := ρ (SpecialLinear.slFinTwoEquitZ K)
    ∃ u : (Module.End K V)ˣ,
      (u : Module.End K V) * Z * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) = X ∧
      (u : Module.End K V) * X * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) = Y ∧
      (u : Module.End K V) * Y * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) = Z := by
  intro ρ X Y Z
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
  let E : Module.End K V := ρ (slFinTwoBasis K 0)
  let F : Module.End K V := ρ (slFinTwoBasis K 1)
  let H : Module.End K V := ρ (slFinTwoBasis K 2)
  have hE : _root_.IsNilpotent E := by
    rw [show E = toEnd K (SpecialLinear.sl (Fin 2) K) V
      (SpecialLinear.single 0 1 zero_ne_one 1) by dsimp only [E, ρ]; simp [slFinTwoBasis_zero]]
    exact t.isNilpotent_toEnd_e
  have hF : _root_.IsNilpotent F := by
    rw [show F = toEnd K (SpecialLinear.sl (Fin 2) K) V
      (SpecialLinear.single 1 0 one_ne_zero 1) by dsimp only [F, ρ]; simp [slFinTwoBasis_one]]
    exact t.isNilpotent_toEnd_f
  let u : (Module.End K V)ˣ := nilpotentExpUnit hF * nilpotentExpUnit hE.neg
  have hu_conj : ∀ T : Module.End K V,
      (u : Module.End K V) * T * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
        expAd (K := ℚ) F
          (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF).exists_pow_apply_eq_zero
          (expAd (K := ℚ) (-E)
            (LieAlgebra.ad_nilpotent_of_nilpotent
              (R := ℚ) hE.neg).exists_pow_apply_eq_zero T) := by
    intro T
    rw [expAd_apply_eq_exp_mul_exp_neg (K := ℚ) hE.neg,
      expAd_apply_eq_exp_mul_exp_neg (K := ℚ) hF]
    simp only [u, Units.val_mul, mul_inv_rev, coe_nilpotentExpUnit, coe_inv_nilpotentExpUnit,
      mul_assoc]
  have hEF : ⁅E, F⁆ = H := by
    rw [← LieHom.map_lie, slFinTwoBasis_zero, slFinTwoBasis_one, t.lie_e_f]
    simp [H, slFinTwoBasis_two]
  have hHE : ⁅H, E⁆ = 2 • E := by
    rw [← LieHom.map_lie, slFinTwoBasis_two, slFinTwoBasis_zero, t.lie_h_e_nsmul, map_nsmul]
    simp [E, slFinTwoBasis_zero]
  have hHF : ⁅H, F⁆ = -(2 • F) := by
    rw [← LieHom.map_lie, slFinTwoBasis_two, slFinTwoBasis_one, t.lie_h_f_nsmul,
      map_neg, map_nsmul]
    simp [F, slFinTwoBasis_one]
  have hnEH : ⁅-E, H⁆ = 2 • E := by rw [neg_lie, ← lie_skew, hHE, neg_neg]
  have hnEF : ⁅-E, F⁆ = -H := by rw [neg_lie, hEF]
  have hFH : ⁅F, H⁆ = 2 • F := by rw [← lie_skew, hHF, neg_neg]
  have hFE : ⁅F, E⁆ = -H := by rw [← lie_skew, hEF]
  let hEnil := (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE.neg).exists_pow_apply_eq_zero
  let hFnil := (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF).exists_pow_apply_eq_zero
  have hexpE_H : expAd (K := ℚ) (-E) hEnil H = H + 2 • E := by
    rw [expAd_apply_of_lie_lie_eq_zero hEnil
      (by rw [hnEH, lie_nsmul, neg_lie, lie_self, neg_zero, smul_zero]), hnEH]
  have hexpE_E : expAd (K := ℚ) (-E) hEnil E = E :=
    expAd_apply_of_lie_eq_zero hEnil (by rw [neg_lie, lie_self, neg_zero])
  have hexpE_F : expAd (K := ℚ) (-E) hEnil F = F - H - E := by
    have h2 : (2 : ℕ) • E = (2 : ℚ) • E := by rw [← Nat.cast_smul_eq_nsmul ℚ]; norm_num
    rw [expAd_apply_of_lie_lie_lie_eq_zero hEnil
      (by rw [hnEF, lie_neg, hnEH, lie_neg, lie_nsmul, neg_lie, lie_self,
        neg_zero, smul_zero, neg_zero]),
      hnEF, lie_neg, hnEH, h2, smul_neg, smul_smul]
    norm_num; abel
  have hexpF_H : expAd (K := ℚ) F hFnil H = H + 2 • F := by
    rw [expAd_apply_of_lie_lie_eq_zero hFnil
      (by rw [hFH, lie_nsmul, lie_self, smul_zero]), hFH]
  have hexpF_F : expAd (K := ℚ) F hFnil F = F := expAd_apply_self F hFnil
  have hexpF_E : expAd (K := ℚ) F hFnil E = E - H - F := by
    have h2 : (2 : ℕ) • F = (2 : ℚ) • F := by rw [← Nat.cast_smul_eq_nsmul ℚ]; norm_num
    rw [expAd_apply_of_lie_lie_lie_eq_zero hFnil
      (by rw [hFE, lie_neg, hFH, lie_neg, lie_nsmul, lie_self, smul_zero, neg_zero]),
      hFE, lie_neg, hFH, h2, smul_neg, smul_smul]
    norm_num; abel
  have hX_eq : X = 2 • E - H := by
    dsimp only [X, E, H]
    rw [SpecialLinear.slFinTwoEquitX_def, map_sub, map_smul, two_smul, two_nsmul]
  have hY_eq : Y = -(2 • F) - H := by
    dsimp only [Y, F, H]
    rw [SpecialLinear.slFinTwoEquitY_def, map_sub, map_neg, map_smul, two_smul, two_nsmul]
  have hZ_eq : Z = H := by
    dsimp only [Z, H]; rw [SpecialLinear.slFinTwoEquitZ_def]
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [hu_conj, hZ_eq, hX_eq, hexpE_H, map_add, map_nsmul, hexpF_H, hexpF_E]
    abel
  · rw [hu_conj, hX_eq, hY_eq, map_sub, map_nsmul, hexpE_E, hexpE_H,
      map_sub, map_add, map_nsmul, hexpF_E, hexpF_H]
    abel
  · rw [hu_conj, hY_eq, hZ_eq, map_sub, map_neg, map_nsmul, hexpE_F, hexpE_H,
      map_sub, map_neg, map_nsmul, map_sub, map_sub, map_add, map_nsmul,
      hexpF_F, hexpF_H, hexpF_E]
    abel

/-- Explicit-diameter equitable $\mathfrak{sl}_2$ realization: on any parity-segregated
finite-dimensional $\mathfrak{sl}_2(K)$-module $V$ over a field $K$ of characteristic zero, there
exist $d \ge 0$ and eigenspace orderings $(W, W', W'')$ with $W''_i = \ker(Z - (2i - d)I)$ making
the equitable generators $(X, Y, Z)$ a reduced bidiagonal triple ordering of diameter $d$. -/
theorem exists_isBidiagonalTripleOrdering_equitableSl2 {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    (hseg : LieModule.IsSegregatedSl2 K V) :
    let ρ := LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
    ∃ (d : ℕ) (W W' W'' : Fin (d + 1) → Submodule K V),
      (∀ i : Fin (d + 1),
        W'' i = (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ K)).eigenspace
          (reducedEigenval d i)) ∧
      IsBidiagonalTripleOrdering
        (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX K))
        (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY K))
        (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ K))
        W W' W'' (reducedEigenval d) (reducedEigenval d) (reducedEigenval d) := by
  intro ρ
  have _ : FiniteDimensional K V := hseg.finiteDimensional
  have _ : Nontrivial V := hseg.nontrivial
  let X := ρ (SpecialLinear.slFinTwoEquitX K)
  let Y := ρ (SpecialLinear.slFinTwoEquitY K)
  let Z := ρ (SpecialLinear.slFinTwoEquitZ K)
  let E := ρ (slFinTwoBasis K 0)
  let F := ρ (slFinTwoBasis K 1)
  have hZ_basis : Z = ρ (slFinTwoBasis K 2) := by
    dsimp only [Z]; rw [SpecialLinear.slFinTwoEquitZ_def]
  obtain ⟨k, N, n, hint, hφ⟩ := exists_isInternal_sl2Std (K := K) (V := V)
  let φ : ∀ r : Fin k, N r ≃ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆ Sl2Std K (n r) :=
    fun r ↦ (hφ r).some
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hempty
    have hk0 : IsEmpty (Fin k) := ⟨fun r ↦ hempty ⟨r, Finset.mem_univ r⟩⟩
    have htop_bot : (⊤ : Submodule K V) = ⊥ := by
      rw [← hint.submodule_iSup_eq_top]
      exact iSup_of_empty _
    exact top_ne_bot htop_bot
  let d : ℕ := Finset.univ.sup' hk_ne n
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hk_ne n
  have hn_le : ∀ r : Fin k, n r ≤ d := fun r ↦ Finset.le_sup' n (Finset.mem_univ r)
  have hcompl := isCompl_sl2EvenSubmodule_sl2OddSubmodule (K := K) (V := V)
  have htop_vec_eig : ∀ r : Fin k,
      ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ∈
        (ρ (slFinTwoBasis K 2)).eigenspace ((n r : ℕ) : K) ∧
      ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ≠ 0 := fun r ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_eigenspace_iff, toEnd_apply_apply]
      have hlie : (φ r).symm ⁅slFinTwoBasis K 2, Sl2Std.basis K (n r) 0⁆ =
          ⁅slFinTwoBasis K 2, (φ r).symm (Sl2Std.basis K (n r) 0)⁆ :=
        (φ r).symm.map_lie (slFinTwoBasis K 2) (Sl2Std.basis K (n r) 0)
      rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis, Fin.val_zero, Nat.cast_zero,
        mul_zero, sub_zero, map_smul] at hlie
      simpa using congrArg Subtype.val hlie.symm
    · intro h0
      have hsub : (φ r).symm (Sl2Std.basis K (n r) 0) = 0 := Subtype.ext h0
      exact (Sl2Std.basis K (n r)).ne_zero 0 ((φ r).symm.injective (hsub.trans (map_zero _).symm))
  have hpar_eq : ∀ r : Fin k, ∃ km : ℕ, n r + 2 * km = d := by
    rcases (isSegregatedSl2_def K V).mp hseg with ⟨_, heven | hodd, _⟩
    · have hall_even : ∀ r : Fin k, Even (n r) := fun r ↦ by
        rcases Nat.even_or_odd (n r) with hev | ⟨m, hm⟩
        · exact hev
        · exfalso
          obtain ⟨heig, hne0⟩ := htop_vec_eig r
          have hoddm : ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ∈ sl2OddSubmodule K V := by
            refine mem_sl2OddSubmodule_of_mem_eigenspace (k := (m : ℤ)) ?_
            convert heig using 2; rw [hm]; push_cast; ring
          have hmem : ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ∈
              sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨heven ▸ LieSubmodule.mem_top _, hoddm⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem
          exact hne0 hmem
      intro r
      obtain ⟨mr, hmr⟩ := hall_even r
      obtain ⟨md, hmd⟩ := hr₀ ▸ hall_even r₀
      have hle := hn_le r
      exact ⟨md - mr, by omega⟩
    · have hall_odd : ∀ r : Fin k, Odd (n r) := fun r ↦ by
        rcases Nat.even_or_odd (n r) with ⟨m, hm⟩ | hodd_r
        · exfalso
          obtain ⟨heig, hne0⟩ := htop_vec_eig r
          have hevm : ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ∈ sl2EvenSubmodule K V := by
            refine mem_sl2EvenSubmodule_of_mem_eigenspace (k := (m : ℤ)) ?_
            convert heig using 2; rw [hm]; push_cast; ring
          have hmem : ((φ r).symm (Sl2Std.basis K (n r) 0) : V) ∈
              sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨hevm, hodd ▸ LieSubmodule.mem_top _⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem
          exact hne0 hmem
        · exact hodd_r
      intro r
      obtain ⟨mr, hmr⟩ := hall_odd r
      obtain ⟨md, hmd⟩ := hr₀ ▸ hall_odd r₀
      have hle := hn_le r
      exact ⟨md - mr, by omega⟩
  let W'' : Fin (d + 1) → Submodule K V := fun i ↦ Z.eigenspace (reducedEigenval d i)
  have hW''_ne : ∀ i : Fin (d + 1), W'' i ≠ ⊥ := fun i hbot ↦ by
    let j : Fin (n r₀ + 1) := ⟨d - (i : ℕ), by omega⟩
    let u := (φ r₀).symm (Sl2Std.basis K (n r₀) j)
    have hu_mem : (u : V) ∈ W'' i := by
      dsimp only [W'']
      rw [hZ_basis, mem_eigenspace_iff, toEnd_apply_apply]
      have hlie : (φ r₀).symm ⁅slFinTwoBasis K 2, Sl2Std.basis K (n r₀) j⁆ =
          ⁅slFinTwoBasis K 2, (φ r₀).symm (Sl2Std.basis K (n r₀) j)⁆ :=
        (φ r₀).symm.map_lie (slFinTwoBasis K 2) (Sl2Std.basis K (n r₀) j)
      rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis, map_smul] at hlie
      have hval : ((n r₀ : K) - 2 * (j : ℕ)) = reducedEigenval d i := by
        have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
        simp only [j, ← hr₀, reducedEigenval_def, Nat.cast_sub hi]
        ring
      rw [hval] at hlie
      simpa using congrArg Subtype.val hlie.symm
    rw [hbot, Submodule.mem_bot] at hu_mem
    have hsub : u = 0 := Subtype.ext hu_mem
    exact (Sl2Std.basis K (n r₀)).ne_zero j ((φ r₀).symm.injective (hsub.trans (map_zero _).symm))
  have hW''_sup : ⨆ i : Fin (d + 1), W'' i = ⊤ := by
    rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
    refine iSup_le fun r ↦ ?_
    obtain ⟨km, hkm⟩ := hpar_eq r
    intro v hv
    have hsp : (φ r ⟨v, hv⟩) ∈ (⊤ : Submodule K (Sl2Std K (n r))) := Submodule.mem_top
    rw [← (Sl2Std.basis K (n r)).span_eq] at hsp
    have hsub : Submodule.span K (Set.range (Sl2Std.basis K (n r))) ≤
        (⨆ i : Fin (d + 1), W'' i).comap
          ((N r).subtype.comp (φ r).symm.toLinearEquiv.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj_le : (j : ℕ) ≤ n r := Nat.le_of_lt_succ j.isLt
      let idx : Fin (d + 1) := ⟨n r + km - (j : ℕ), by omega⟩
      refine Submodule.mem_iSup_of_mem idx ?_
      dsimp only [W'']
      rw [hZ_basis, mem_eigenspace_iff, toEnd_apply_apply]
      have hlie : (φ r).symm ⁅slFinTwoBasis K 2, Sl2Std.basis K (n r) j⁆ =
          ⁅slFinTwoBasis K 2, (φ r).symm (Sl2Std.basis K (n r) j)⁆ :=
        (φ r).symm.map_lie (slFinTwoBasis K 2) (Sl2Std.basis K (n r) j)
      rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis, map_smul] at hlie
      have hval : ((n r : K) - 2 * (j : ℕ)) = reducedEigenval d idx := by
        have hle' : (j : ℕ) ≤ n r + km := by omega
        simp only [idx, reducedEigenval_def, ← hkm, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_sub hle']
        ring
      rw [hval] at hlie
      simpa using congrArg Subtype.val hlie.symm
    have hmem := hsub hsp
    simpa using hmem
  have hZ_ord : IsEigenspaceOrdering Z W'' (reducedEigenval d) :=
    ⟨reducedEigenval_injective d, fun _ ↦ rfl, hW''_ne, hW''_sup⟩
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hE_map : ∀ i : Fin (d + 1), ∀ v ∈ W'' i, E v ∈ subAt W'' ((i : ℤ) + 1) := by
    intro i v hv
    have hv' : v ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))).eigenspace
        (reducedEigenval d i) := by
      simpa [W'', ρ, hZ_basis, slFinTwoBasis_two] using hv
    have hEv : E v ∈ Z.eigenspace (reducedEigenval d i + 2) := by
      have hm := lie_mem_eigenspace_add_two t hv'
      simpa [E, ρ, hZ_basis, slFinTwoBasis_zero, slFinTwoBasis_two] using hm
    by_cases hi : (i : ℕ) < d
    · have hsub : subAt W'' ((i : ℤ) + 1) = W'' ⟨(i : ℕ) + 1, by omega⟩ := by
        simpa [Nat.cast_add, Nat.cast_one] using subAt_natCast W'' (show (i : ℕ) + 1 ≤ d by omega)
      rw [hsub]
      convert hEv using 2
      simp only [reducedEigenval_def, Nat.cast_add, Nat.cast_one]
      ring
    · have hieq : (i : ℕ) = d := by have := i.isLt; omega
      rw [hieq, subAt_gt W'' (by omega)]
      have hbot : Z.eigenspace (reducedEigenval d i + 2) = ⊥ := by
        by_contra hne
        obtain ⟨j, hj⟩ := hZ_ord.hasEigenvalue_iff.mp (hasEigenvalue_iff.mpr hne)
        have hint : 2 * (j : ℤ) - (d : ℤ) = 2 * (i : ℤ) - (d : ℤ) + 2 := by
          simp only [reducedEigenval_def] at hj
          exact_mod_cast hj
        have _hjlt := j.isLt
        omega
      rwa [hbot] at hEv
  have hF_map : ∀ i : Fin (d + 1), ∀ v ∈ W'' i, F v ∈ subAt W'' ((i : ℤ) - 1) := by
    intro i v hv
    have hv' : v ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V
        (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))).eigenspace
        (reducedEigenval d i) := by
      simpa [W'', ρ, hZ_basis, slFinTwoBasis_two] using hv
    have hFv : F v ∈ Z.eigenspace (reducedEigenval d i - 2) := by
      have hm := lie_mem_eigenspace_sub_two t hv'
      simpa [F, ρ, hZ_basis, slFinTwoBasis_one, slFinTwoBasis_two] using hm
    by_cases hi : 0 < (i : ℕ)
    · have hsub : subAt W'' ((i : ℤ) - 1) = W'' ⟨(i : ℕ) - 1, by omega⟩ := by
        rw [show (i : ℤ) - 1 = (((i : ℕ) - 1 : ℕ) : ℤ) by omega]
        exact subAt_natCast W'' (by have := i.isLt; omega)
      rw [hsub]
      convert hFv using 2
      simp only [reducedEigenval_def, Nat.cast_sub hi, Nat.cast_one]
      ring
    · have hieq : (i : ℕ) = 0 := by omega
      rw [hieq, Nat.cast_zero, zero_sub, subAt_lt_zero W'' (by omega)]
      have hbot : Z.eigenspace (reducedEigenval d i - 2) = ⊥ := by
        by_contra hne
        obtain ⟨j, hj⟩ := hZ_ord.hasEigenvalue_iff.mp (hasEigenvalue_iff.mpr hne)
        have hint : 2 * (j : ℤ) - (d : ℤ) = 2 * (i : ℤ) - (d : ℤ) - 2 := by
          simp only [reducedEigenval_def] at hj
          exact_mod_cast hj
        omega
      rwa [hbot] at hFv
  have hZX_map : ∀ i : Fin (d + 1), (W'' i).map X ≤ W'' i ⊔ subAt W'' ((i : ℤ) + 1) := by
    rintro i _ ⟨v, hv, rfl⟩
    have hX_def : X v = (2 : K) • E v - Z v := by
      dsimp only [X, E, Z]
      rw [SpecialLinear.slFinTwoEquitX_def, SpecialLinear.slFinTwoEquitZ_def,
        map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hX_def, hZ_ord.apply_mem hv]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (hE_map i v hv)))
      (Submodule.mem_sup_left ((W'' i).smul_mem _ hv))
  have hZY_map : ∀ i : Fin (d + 1), (W'' i).map Y ≤ subAt W'' ((i : ℤ) - 1) ⊔ W'' i := by
    rintro i _ ⟨v, hv, rfl⟩
    have hY_def : Y v = -((2 : K) • F v) - Z v := by
      dsimp only [Y, F, Z]
      rw [SpecialLinear.slFinTwoEquitY_def, SpecialLinear.slFinTwoEquitZ_def,
        map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply]
    rw [hY_def, hZ_ord.apply_mem hv]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hF_map i v hv))))
      (Submodule.mem_sup_right ((W'' i).smul_mem _ hv))
  have hXZ_lie : X * Z - Z * X = (-4 : K) • E := by
    change ⁅X, Z⁆ = (-4 : K) • E
    dsimp only [X, Z, E]
    rw [← LieHom.map_lie, SpecialLinear.slFinTwoEquitX_def, SpecialLinear.slFinTwoEquitZ_def]
    have heh : ⁅slFinTwoBasis K 0, slFinTwoBasis K 2⁆ = -((2 : K) • slFinTwoBasis K 0) := by
      rw [← lie_skew, lie_slFinTwoBasis_two_zero]
    rw [sub_lie, smul_lie, lie_self, sub_zero, heh, map_smul, map_neg, map_smul]
    module
  have hYZ_lie : Y * Z - Z * Y = (-4 : K) • F := by
    change ⁅Y, Z⁆ = (-4 : K) • F
    dsimp only [Y, Z, F]
    rw [← LieHom.map_lie, SpecialLinear.slFinTwoEquitY_def, SpecialLinear.slFinTwoEquitZ_def]
    have hfh : ⁅slFinTwoBasis K 1, slFinTwoBasis K 2⁆ = (2 : K) • slFinTwoBasis K 1 := by
      rw [← lie_skew, lie_slFinTwoBasis_two_one, neg_neg]
    rw [sub_lie, neg_lie, smul_lie, lie_self, sub_zero, hfh, map_neg, map_smul, map_smul]
    module
  have hN_inv : ∀ (x : SpecialLinear.sl (Fin 2) K) (k : ℕ) (r : Fin _),
      ∀ v ∈ (N r).toSubmodule, ((ρ x) ^ k) v ∈ (N r).toSubmodule := by
    intro x m
    induction m with
    | zero => intro r v hv; simpa using hv
    | succ m ih =>
      intro r v hv
      rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
      exact (N r).lie_mem (ih r v hv)
  have hZX_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((X * Z - Z * X) ^ (d - 2 * (i : ℕ))))
        (W'' i : Set V) (W'' ⟨d - i, by omega⟩ : Set V) := by
    intro i hi
    let s : ℕ := d - 2 * (i : ℕ)
    have hWi : W'' i = (ρ (slFinTwoBasis K 2)).eigenspace (-(s : K)) := by
      dsimp only [W'']; rw [hZ_basis]; congr 1
      simp only [s, reducedEigenval_def, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hWrev : W'' ⟨d - i, by omega⟩ = (ρ (slFinTwoBasis K 2)).eigenspace (s : K) := by
      dsimp only [W'']; rw [hZ_basis]; congr 1
      have hle : (i : ℕ) ≤ d := by omega
      simp only [s, reducedEigenval_def, Nat.cast_sub hle, Nat.cast_sub hi,
        Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hXZ_lie, smul_pow, hWi, hWrev]
    have hc : ((-4 : K) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
    have hEs : Set.BijOn (⇑(E ^ s))
        (((ρ (slFinTwoBasis K 2)).eigenspace (-(s : K))) : Set V)
        (((ρ (slFinTwoBasis K 2)).eigenspace (s : K)) : Set V) :=
      bijOn_eigenspace_of_isInternal hint
        (fun r v hv ↦ by rw [toEnd_apply_apply]; exact (N r).lie_mem hv)
        (hN_inv _ s) fun r ↦ (summand_bijOn_pow_toEnd (N r) (φ r) s).1
    refine ⟨fun x hx ↦ SetLike.mem_coe.mpr (Submodule.smul_mem _ _ (hEs.mapsTo hx)),
      fun x hx y hy hxy ↦ hEs.injOn hx hy (smul_right_injective V hc hxy), fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hfx⟩ := hEs.surjOn (Submodule.smul_mem _ ((-4 : K) ^ s)⁻¹ hy)
    refine ⟨x, hx, ?_⟩
    dsimp only [s] at hfx hc
    rw [LinearMap.smul_apply, hfx, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hZY_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((Y * Z - Z * Y) ^ (d - 2 * (i : ℕ))))
        (W'' ⟨d - i, by omega⟩ : Set V) (W'' i : Set V) := by
    intro i hi
    let s : ℕ := d - 2 * (i : ℕ)
    have hWi : W'' i = (ρ (slFinTwoBasis K 2)).eigenspace (-(s : K)) := by
      dsimp only [W'']; rw [hZ_basis]; congr 1
      simp only [s, reducedEigenval_def, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hWrev : W'' ⟨d - i, by omega⟩ = (ρ (slFinTwoBasis K 2)).eigenspace (s : K) := by
      dsimp only [W'']; rw [hZ_basis]; congr 1
      have hle : (i : ℕ) ≤ d := by omega
      simp only [s, reducedEigenval_def, Nat.cast_sub hle, Nat.cast_sub hi,
        Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hYZ_lie, smul_pow, hWrev, hWi]
    have hc : ((-4 : K) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
    have hFs : Set.BijOn (⇑(F ^ s))
        (((ρ (slFinTwoBasis K 2)).eigenspace (s : K)) : Set V)
        (((ρ (slFinTwoBasis K 2)).eigenspace (-(s : K))) : Set V) :=
      bijOn_eigenspace_of_isInternal hint
        (fun r v hv ↦ by rw [toEnd_apply_apply]; exact (N r).lie_mem hv)
        (hN_inv _ s) fun r ↦ (summand_bijOn_pow_toEnd (N r) (φ r) s).2
    refine ⟨fun x hx ↦ SetLike.mem_coe.mpr (Submodule.smul_mem _ _ (hFs.mapsTo hx)),
      fun x hx y hy hxy ↦ hFs.injOn hx hy (smul_right_injective V hc hxy), fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hfx⟩ := hFs.surjOn (Submodule.smul_mem _ ((-4 : K) ^ s)⁻¹ hy)
    refine ⟨x, hx, ?_⟩
    dsimp only [s] at hfx hc
    rw [LinearMap.smul_apply, hfx, smul_smul, mul_inv_cancel₀ hc, one_smul]
  obtain ⟨u, huZ, huX, huY⟩ := exists_equit_cyclic_unit (K := K) (V := V)
  let W : Fin (d + 1) → Submodule K V := fun i ↦ (W'' i).map (u : Module.End K V)
  let W' : Fin (d + 1) → Submodule K V := fun i ↦ (W i).map (u : Module.End K V)
  have hX_ord : IsEigenspaceOrdering X W (reducedEigenval d) :=
    isEigenspaceOrdering_conj_unit hZ_ord u huZ
  have hY_ord : IsEigenspaceOrdering Y W' (reducedEigenval d) :=
    isEigenspaceOrdering_conj_unit hX_ord u huX
  have hXY_map : ∀ i : Fin (d + 1), (W i).map Y ≤ W i ⊔ subAt W ((i : ℤ) + 1) :=
    mapsTo_succ_conj_unit hZX_map u huX
  have hXZ_map : ∀ i : Fin (d + 1), (W i).map Z ≤ subAt W ((i : ℤ) - 1) ⊔ W i :=
    mapsTo_pred_conj_unit hZY_map u huY
  have hYZ_map : ∀ i : Fin (d + 1), (W' i).map Z ≤ W' i ⊔ subAt W' ((i : ℤ) + 1) :=
    mapsTo_succ_conj_unit hXY_map u huY
  have hYX_map : ∀ i : Fin (d + 1), (W' i).map X ≤ subAt W' ((i : ℤ) - 1) ⊔ W' i :=
    mapsTo_pred_conj_unit hXZ_map u huZ
  have hXY_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((Y * X - X * Y) ^ (d - 2 * (i : ℕ))))
        (W i : Set V) (W ⟨d - i, by omega⟩ : Set V) :=
    fun i hi ↦ bijOn_pow_lie_conj_unit (hZX_bij i hi) u huZ huX
  have hXZ_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((Z * X - X * Z) ^ (d - 2 * (i : ℕ))))
        (W ⟨d - i, by omega⟩ : Set V) (W i : Set V) :=
    fun i hi ↦ bijOn_pow_lie_conj_unit (hZY_bij i hi) u huZ huY
  have hYZ_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((Z * Y - Y * Z) ^ (d - 2 * (i : ℕ))))
        (W' i : Set V) (W' ⟨d - i, by omega⟩ : Set V) :=
    fun i hi ↦ bijOn_pow_lie_conj_unit (hXY_bij i hi) u huX huY
  have hYX_bij : ∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((X * Y - Y * X) ^ (d - 2 * (i : ℕ))))
        (W' ⟨d - i, by omega⟩ : Set V) (W' i : Set V) :=
    fun i hi ↦ bijOn_pow_lie_conj_unit (hXZ_bij i hi) u huX huZ
  exact ⟨d, W, W', W'', fun _ ↦ rfl,
    ⟨hX_ord, hY_ord, hZ_ord, hXY_map, hXZ_map, hYZ_map, hYX_map, hZX_map, hZY_map,
      hXY_bij, hXZ_bij, hYZ_bij, hYX_bij, hZX_bij, hZY_bij⟩⟩

/-- Equitable $\mathfrak{sl}_2$ realization of reduced bidiagonal triples: on any
parity-segregated finite-dimensional $\mathfrak{sl}_2(K)$-module over a characteristic-zero
field, the equitable generators $(X, Y, Z)$ form a reduced bidiagonal triple. -/
theorem isReducedBidiagonalTriple_equitableSl2 {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    (hseg : LieModule.IsSegregatedSl2 K V) :
    let ρ := LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
    IsReducedBidiagonalTriple
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX K))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY K))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ K)) := by
  obtain ⟨d, W, W', W'', _, hord⟩ := exists_isBidiagonalTripleOrdering_equitableSl2 hseg
  exact ⟨d, W, W', W'', hord⟩

private lemma isSegregatedSl2_of_isEigenspaceOrdering_equitZ {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V]
    {d : ℕ} {W'' : Fin (d + 1) → Submodule K V}
    (hZ : IsEigenspaceOrdering
      (LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
        (LieAlgebra.SpecialLinear.slFinTwoEquitZ K)) W'' (reducedEigenval d)) :
    LieModule.IsSegregatedSl2 K V := by
  refine (LieModule.isSegregatedSl2_iff K V).mpr ⟨?_, hZ.nontrivial⟩
  have hZ_eq : LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
      (LieAlgebra.SpecialLinear.slFinTwoEquitZ K) =
      LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) := by
    rw [SpecialLinear.slFinTwoEquitZ_def]
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    refine (LieSubmodule.toSubmodule_eq_top _).mp (eq_top_iff.mpr ?_)
    rw [← hZ.2.2.2]
    refine iSup_le fun i v hv ↦ ?_
    rw [hZ.2.1 i, hZ_eq] at hv
    refine LieModule.mem_sl2EvenSubmodule_of_mem_eigenspace (k := (i : ℤ) - (m : ℤ)) ?_
    convert hv using 2
    simp only [reducedEigenval_def]; push_cast; ring
  · right
    refine (LieSubmodule.toSubmodule_eq_top _).mp (eq_top_iff.mpr ?_)
    rw [← hZ.2.2.2]
    refine iSup_le fun i v hv ↦ ?_
    rw [hZ.2.1 i, hZ_eq] at hv
    refine LieModule.mem_sl2OddSubmodule_of_mem_eigenspace (k := (i : ℤ) - (m : ℤ) - 1) ?_
    convert hv using 2
    simp only [reducedEigenval_def]; push_cast; ring

/-- Equivalence between parity segregation and reduced bidiagonal triple action of the equitable
generators on a finite-dimensional $\mathfrak{sl}_2(K)$-module in characteristic zero. -/
theorem isReducedBidiagonalTriple_equitableSl2_iff {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    let ρ := LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
    IsReducedBidiagonalTriple
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX K))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY K))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ K)) ↔
    LieModule.IsSegregatedSl2 K V :=
  ⟨fun ⟨_, _, _, _, hord⟩ ↦ isSegregatedSl2_of_isEigenspaceOrdering_equitZ hord.2.2.1,
    isReducedBidiagonalTriple_equitableSl2⟩

/-- Equitable $\mathfrak{sl}_2$ realization of reduced bidiagonal pairs: on any parity-segregated
finite-dimensional $\mathfrak{sl}_2(K)$-module over a characteristic-zero field, the equitable
generators $(X, Y)$ form a reduced bidiagonal pair. -/
theorem isReducedBidiagonalPair_equitableSl2 {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    (hseg : LieModule.IsSegregatedSl2 K V) :
    let ρ := LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
    IsReducedBidiagonalPair
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX K))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY K)) :=
  (isReducedBidiagonalTriple_equitableSl2 hseg).toReducedPair₁₂

end EquitableSl2Realization

section TripleExtension

open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Equitable commutator relation for a reduced bidiagonal pair: over an arbitrary field and
vector space, every reduced bidiagonal pair $(A, A')$ satisfies $A A' - A' A = 2 A + 2 A'$. -/
theorem IsReducedBidiagonalPair.lie_eq_two_smul_add {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A A' : Module.End K V}
    (h : IsReducedBidiagonalPair A A') :
    A * A' - A' * A = (2 : K) • A + (2 : K) • A' := by
  rcases h with ⟨d, W, W', hord⟩
  ext v
  refine Submodule.iSup_induction (motive := fun x ↦
    (A * A' - A' * A) x = ((2 : K) • A + (2 : K) • A') x) W
    (hord.1.2.2.2.symm ▸ Submodule.mem_top) (fun i x hx ↦ ?_) (by simp)
    fun _ _ hx hy ↦ by simp [map_add, hx, hy]
  have hAx : A x = reducedEigenval (R := K) d i • x := hord.1.apply_mem hx
  by_cases hi : (i : ℕ) < d
  · have hstep := (hord.sub_smul_mem_succ hi hx).2
    have hdiff : (reducedEigenval (R := K) d i - reducedEigenval d ⟨(i : ℕ) + 1, by omega⟩) =
        (-2 : K) := by
      simp only [reducedEigenval_def, Nat.cast_add, Nat.cast_one]; ring
    have hrev : revReducedEigenval (R := K) d i = -reducedEigenval d i := by
      simp only [reducedEigenval_def, revReducedEigenval_def]; ring
    rw [hdiff, hrev] at hstep
    have hneg : (A * A' - A' * A) x = -(A' * A - A * A') x := by
      simp only [LinearMap.sub_apply]; abel
    rw [hneg, hstep]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hAx, neg_smul,
      sub_neg_eq_add]
    module
  · have hid : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; have := i.isLt; omega)
    subst hid
    have hA'0 := hord.mem_succ_of_sub_smul_eq hx
    have hA'x : A' x = -(d : K) • x := by
      have h1 : A' x = revReducedEigenval (R := K) d ⟨d, Nat.lt_succ_self d⟩ • x :=
        sub_eq_zero.mp (by simpa only [LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self] using hA'0)
      rw [h1]
      have hd : revReducedEigenval (R := K) d ⟨d, Nat.lt_succ_self d⟩ = -(d : K) := by
        simp only [revReducedEigenval_def]; ring
      rw [hd]
    have hAx' : A x = (d : K) • x := by
      rw [hAx]
      have hd : reducedEigenval (R := K) d ⟨d, Nat.lt_succ_self d⟩ = (d : K) := by
        simp only [reducedEigenval_def]; ring
      rw [hd]
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hA'x, hAx', map_smul, map_smul, hAx', hA'x]
    module

/-- Left eigenspace one-step commutator formula for a reduced bidiagonal pair ordering: for
$v \in W_i$, $[A, A']v = 2(A' - (d - 2i)I)v$. -/
theorem IsBidiagonalPairOrdering.reduced_lie_apply_mem_left {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V}
    (h : IsBidiagonalPairOrdering A A' W W' (reducedEigenval d) (revReducedEigenval d))
    {i : Fin (d + 1)} {v : V} (hv : v ∈ W i) :
    (A * A' - A' * A) v =
      (2 : K) • (A' - revReducedEigenval (R := K) d i • (1 : Module.End K V)) v := by
  have hlie := LinearMap.congr_fun (IsReducedBidiagonalPair.lie_eq_two_smul_add ⟨d, W, W', h⟩) v
  rw [hlie]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    h.1.apply_mem hv]
  have hsum : revReducedEigenval (R := K) d i = -reducedEigenval d i := by
    simp only [reducedEigenval_def, revReducedEigenval_def]; ring
  rw [hsum]
  module

/-- Right eigenspace one-step commutator formula for a reduced bidiagonal pair ordering: for
$v \in W'_i$, $[A, A']v = 2(A - (2i - d)I)v$. -/
theorem IsBidiagonalPairOrdering.reduced_lie_apply_mem_right {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V}
    (h : IsBidiagonalPairOrdering A A' W W' (reducedEigenval d) (revReducedEigenval d))
    {i : Fin (d + 1)} {v : V} (hv : v ∈ W' i) :
    (A * A' - A' * A) v =
      (2 : K) • (A - reducedEigenval (R := K) d i • (1 : Module.End K V)) v := by
  have hlie := LinearMap.congr_fun (IsReducedBidiagonalPair.lie_eq_two_smul_add ⟨d, W, W', h⟩) v
  rw [hlie]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    h.2.1.apply_mem hv]
  have hsum : revReducedEigenval (R := K) d i = -reducedEigenval d i := by
    simp only [reducedEigenval_def, revReducedEigenval_def]; ring
  rw [hsum]
  module

private lemma inf_lower_upper_of_iSupIndep {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {d : ℕ} {S : Fin (d + 1) → Submodule K V} (hS : iSupIndep S) (k : ℤ) :
    lowerFiltration S k ⊓ upperFiltration S k ≤ subAt S k := by
  rintro y ⟨hyL, hyU⟩
  rw [← lowerFiltration_pred_sup S k] at hyL
  rcases Submodule.mem_sup.mp hyL with ⟨a, ha, b, hb, hab⟩
  have hdisj : Disjoint (lowerFiltration S (k - 1)) (upperFiltration S k) := by
    have hd : Disjoint {j : Fin (d + 1) | (j : ℤ) ≤ k - 1} {j : Fin (d + 1) | k ≤ (j : ℤ)} :=
      Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ by simp only [Set.mem_ofPred_eq] at hj₁ hj₂; omega
    simpa only [lowerFiltration_def, upperFiltration_def, Set.mem_ofPred_eq] using
      hS.disjoint_biSup_biSup hd
  have haU : a ∈ upperFiltration S k := by
    rw [show a = y - b by rw [← hab]; abel]
    exact (upperFiltration S k).sub_mem hyU (subAt_le_upperFiltration S le_rfl hb)
  have ha0 : a = 0 := Submodule.disjoint_def.mp hdisj a ha haU
  rwa [← hab, ha0, zero_add]

private lemma splitEnd_lie_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A A' T : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V}
    (hord : IsBidiagonalPairOrdering A A' W W' (reducedEigenval d) (revReducedEigenval d))
    (hT : ∀ r : Fin (d + 1), ∀ x ∈ splitSubmodule W W' r,
      T x = revReducedEigenval (R := K) d r • x) :
    T * A - A * T = (2 : K) • T + (2 : K) • A := by
  let S := splitSubmodule W W'
  have hS := hord.isDecomposition_splitSubmodule
  ext v
  refine Submodule.iSup_induction (motive := fun x ↦
    (T * A - A * T) x = ((2 : K) • T + (2 : K) • A) x) S
    (hS.iSup_eq_top.symm ▸ Submodule.mem_top) (fun r x hx ↦ ?_) (by simp)
    fun _ _ hx hy ↦ by simp [map_add, hx, hy]
  let y : V := A x - reducedEigenval (R := K) d r • x
  have hyL : y ∈ lowerFiltration S ((r : ℤ) - 1) := by
    rw [hord.lowerFiltration_splitSubmodule_eq]
    have hxL : x ∈ lowerFiltration W ((r : ℤ) - 1) ⊔ W r := by
      rw [lowerFiltration_pred_sup_fin]
      exact (splitSubmodule_def W W' r ▸ inf_le_left) hx
    rcases Submodule.mem_sup.mp hxL with ⟨u, hu, w, hw, rfl⟩
    dsimp only [y]
    have hw0 : A w - reducedEigenval (R := K) d r • w = 0 := by rw [hord.1.apply_mem hw, sub_self]
    rw [map_add, smul_add, show A u + A w -
        (reducedEigenval (R := K) d r • u + reducedEigenval (R := K) d r • w) =
        (A u - reducedEigenval (R := K) d r • u) +
        (A w - reducedEigenval (R := K) d r • w) by abel, hw0, add_zero]
    refine (lowerFiltration W ((r : ℤ) - 1)).sub_mem ?_
      ((lowerFiltration W ((r : ℤ) - 1)).smul_mem _ hu)
    rw [lowerFiltration_def] at hu
    refine Submodule.iSup_induction (motive := fun z ↦ A z ∈ lowerFiltration W ((r : ℤ) - 1))
      (fun j : Fin (d + 1) ↦ ⨆ (_ : (j : ℤ) ≤ (r : ℤ) - 1), W j) hu (fun j z hz ↦ ?_)
      (by simp) fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb
    by_cases hj : (j : ℤ) ≤ (r : ℤ) - 1
    · simp only [hj, iSup_pos] at hz
      rw [hord.1.apply_mem hz]
      exact (lowerFiltration W ((r : ℤ) - 1)).smul_mem _ (le_lowerFiltration W hj hz)
    · simp [hj] at hz; simp [hz]
  have hyU : y ∈ upperFiltration S ((r : ℤ) - 1) := by
    rw [hord.upperFiltration_splitSubmodule_eq,
      show (d : ℤ) - ((r : ℤ) - 1) = (d : ℤ) - (r : ℤ) + 1 by omega]
    have hxL' : x ∈ lowerFiltration W' ((d : ℤ) - (r : ℤ)) :=
      (splitSubmodule_def W W' r ▸ inf_le_right) hx
    refine (lowerFiltration W' ((d : ℤ) - (r : ℤ) + 1)).sub_mem ?_
      (lowerFiltration_monotone W' (by omega) ((lowerFiltration W' _).smul_mem _ hxL'))
    rw [lowerFiltration_def] at hxL'
    refine Submodule.iSup_induction
      (motive := fun z ↦ A z ∈ lowerFiltration W' ((d : ℤ) - (r : ℤ) + 1))
      (fun j : Fin (d + 1) ↦ ⨆ (_ : (j : ℤ) ≤ (d : ℤ) - (r : ℤ)), W' j) hxL'
      (fun j z hz ↦ ?_) (by simp) fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb
    by_cases hj : (j : ℤ) ≤ (d : ℤ) - (r : ℤ)
    · simp only [hj, iSup_pos] at hz
      exact (sup_le (le_lowerFiltration W' (by omega))
        (subAt_le_lowerFiltration W' (by omega))) (hord.2.2.2.1 j (Submodule.mem_map_of_mem hz))
    · simp [hj] at hz; simp [hz]
  have hy_sub : y ∈ subAt S ((r : ℤ) - 1) :=
    inf_lower_upper_of_iSupIndep hS.iSupIndep ((r : ℤ) - 1) ⟨hyL, hyU⟩
  have hTy : T y = (revReducedEigenval (R := K) d r + 2) • y := by
    by_cases hr0 : 0 < (r : ℕ)
    · have hsub : subAt S ((r : ℤ) - 1) = S ⟨(r : ℕ) - 1, by omega⟩ := by
        rw [show (r : ℤ) - 1 = (((r : ℕ) - 1 : ℕ) : ℤ) by omega]
        exact subAt_natCast S (by have := r.isLt; omega)
      rw [hsub] at hy_sub
      rw [hT _ y hy_sub]
      congr 1
      simp only [revReducedEigenval_def, Nat.cast_sub hr0, Nat.cast_one]; ring
    · have hr_eq : (r : ℕ) = 0 := by omega
      rw [hr_eq, Nat.cast_zero, zero_sub, subAt_lt_zero S (by omega), Submodule.mem_bot] at hy_sub
      rw [hy_sub, map_zero, smul_zero]
  have hAx : A x = reducedEigenval (R := K) d r • x + y := by dsimp only [y]; abel
  have hTx : T x = revReducedEigenval (R := K) d r • x := hT r x hx
  have hrev : revReducedEigenval (R := K) d r = -reducedEigenval d r := by
    simp only [reducedEigenval_def, revReducedEigenval_def]; ring
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, hAx, hTx, map_add, map_smul, hTy, smul_add, smul_smul, hrev]
  module

/-- Every finite-dimensional reduced bidiagonal triple $(A, A', A'')$ satisfying the equitable
relations induces a parity-segregated $\mathfrak{sl}_2(K)$-module structure via
`LieAlgebra.SpecialLinear.lieHomOfEquitableTriple`. -/
theorem IsReducedBidiagonalTriple.isSegregatedSl2_of_isEquitableTriple
    {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'')
    (hEquit : LieAlgebra.IsEquitableTriple A A' A'') :
    let _ : LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V :=
      LieRingModule.compLieHom V
        (LieAlgebra.SpecialLinear.lieHomOfEquitableTriple (K := K) hEquit)
    let _ : LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V :=
      LieModule.compLieHom V
        (LieAlgebra.SpecialLinear.lieHomOfEquitableTriple (K := K) hEquit)
    LieModule.IsSegregatedSl2 K V := by
  intro _ _
  rcases h with ⟨d, W, W', W'', hord⟩
  have hZ : LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
      (LieAlgebra.SpecialLinear.slFinTwoEquitZ K) = A'' := by
    ext v
    simp [LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply]
  exact isSegregatedSl2_of_isEigenspaceOrdering_equitZ (hZ.symm ▸ hord.2.2.1)

/-- Canonical extension of a reduced bidiagonal pair to an equitable reduced bidiagonal triple:
over a field of characteristic zero, every reduced bidiagonal pair $(A, A')$ on a
finite-dimensional space $V$ extends via the split subspace decomposition to a reduced bidiagonal
triple $(A, A', A'')$ of the same shape satisfying the equitable $\mathfrak{sl}_2$ relations. -/
theorem IsReducedBidiagonalPair.exists_isReducedBidiagonalTriple_extension
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A A' : Module.End K V}
    (h : IsReducedBidiagonalPair A A') :
    ∃ A'' : Module.End K V,
      IsReducedBidiagonalTriple A A' A'' ∧
      LieAlgebra.IsEquitableTriple A A' A'' ∧
      ∀ (d : ℕ) (W W' : Fin (d + 1) → Submodule K V),
        IsBidiagonalPairOrdering A A' W W' (reducedEigenval d) (revReducedEigenval d) →
        ∃ W'' : Fin (d + 1) → Submodule K V,
          (∀ i : Fin (d + 1), W'' i = splitSubmodule W W' (Fin.rev i)) ∧
          (∀ i : Fin (d + 1),
            _root_.Module.finrank K ↥(W'' i) = _root_.Module.finrank K ↥(W i)) ∧
          IsBidiagonalTripleOrdering A A' A'' W (fun j ↦ W' (Fin.rev j)) W''
            (reducedEigenval d) (reducedEigenval d) (reducedEigenval d) := by
  rcases h with ⟨d, W, W', hord⟩
  let S : Fin (d + 1) → Submodule K V := splitSubmodule W W'
  have hS : IsDecomposition S := hord.isDecomposition_splitSubmodule
  let eS : (⨁ r : Fin (d + 1), ↥(S r)) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS.isInternal
  let A'' : Module.End K V :=
    (DirectSum.toModule K (Fin (d + 1)) V fun r ↦
      revReducedEigenval (R := K) d r • (S r).subtype).comp eS.symm.toLinearMap
  have hA''_act : ∀ r : Fin (d + 1), ∀ x ∈ S r,
      A'' x = revReducedEigenval (R := K) d r • x := by
    intro r x hx
    have heS : eS.symm x = DirectSum.lof K (Fin (d + 1)) (fun j ↦ ↥(S j)) r ⟨x, hx⟩ := by
      apply eS.injective
      rw [eS.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of S r ⟨x, hx⟩).symm
    dsimp only [A'']
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, heS, DirectSum.toModule_lof,
      LinearMap.smul_apply, Submodule.subtype_apply]
  let W''₀ : Fin (d + 1) → Submodule K V := fun i ↦ S (Fin.rev i)
  have hW''₀_ord : IsEigenspaceOrdering A'' W''₀ (reducedEigenval d) := by
    refine isEigenspaceOrdering_of_le (reducedEigenval_injective d)
      (fun i x hx ↦ ?_) (fun i ↦ hS.ne_bot (Fin.rev i)) ?_
    · rw [mem_eigenspace_iff, hA''_act (Fin.rev i) x hx, revReducedEigenval_rev]
    · rw [← hS.iSup_eq_top]
      exact Fin.rev_surjective.iSup_comp S
  have hZX : A'' * A - A * A'' = (2 : K) • A'' + (2 : K) • A :=
    splitEnd_lie_left hord hA''_act
  have hord_neg : IsBidiagonalPairOrdering (-A') (-A) W' W
      (reducedEigenval d) (revReducedEigenval d) := by
    have hneg := (hord.affineShift (neg_ne_zero.mpr one_ne_zero)
      (neg_ne_zero.mpr one_ne_zero) 0 0).symm
    have h1 : (fun i : Fin (d + 1) ↦ (-1 : K) * revReducedEigenval d i + 0) =
        reducedEigenval d := by ext i; simp [reducedEigenval_def, revReducedEigenval_def]
    have h2 : (fun i : Fin (d + 1) ↦ (-1 : K) * reducedEigenval d i + 0) =
        revReducedEigenval d := by ext i; simp [reducedEigenval_def, revReducedEigenval_def]
    have ha1 : (-1 : K) • A' + (0 : K) • 1 = -A' := by simp
    have ha2 : (-1 : K) • A + (0 : K) • 1 = -A := by simp
    rwa [h1, h2, ha1, ha2] at hneg
  have hnegA''_act : ∀ r : Fin (d + 1), ∀ x ∈ splitSubmodule W' W r,
      (-A'') x = revReducedEigenval (R := K) d r • x := by
    intro r x hx
    rw [splitSubmodule_swap] at hx
    rw [LinearMap.neg_apply, hA''_act (Fin.rev r) x hx, revReducedEigenval_rev]
    have hrev : -reducedEigenval (R := K) d r = revReducedEigenval d r := by
      simp only [reducedEigenval_def, revReducedEigenval_def]; ring
    rw [← neg_smul, hrev]
  have hYZ : A' * A'' - A'' * A' = (2 : K) • A' + (2 : K) • A'' := by
    have h1 := congrArg Neg.neg (splitEnd_lie_left hord_neg hnegA''_act)
    have h2 : -((-A'') * (-A') - (-A') * (-A'')) = A' * A'' - A'' * A' := by
      simp only [neg_mul, mul_neg, neg_neg, neg_sub]
    rw [h2] at h1
    rw [h1]
    module
  have hXY : A * A' - A' * A = (2 : K) • A + (2 : K) • A' :=
    IsReducedBidiagonalPair.lie_eq_two_smul_add ⟨d, W, W', hord⟩
  have hEquit : LieAlgebra.IsEquitableTriple A A' A'' := by
    rw [LieAlgebra.isEquitableTriple_iff_smul K]
    exact ⟨hXY, hYZ, hZX⟩
  let φ := LieAlgebra.SpecialLinear.lieHomOfEquitableTriple (K := K) hEquit
  let _ : LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V :=
    LieRingModule.compLieHom V φ
  let _ : LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V :=
    LieModule.compLieHom V φ
  have hρX : LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
      (LieAlgebra.SpecialLinear.slFinTwoEquitX K) = A := by
    ext v; simp [φ, LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply]
  have hρY : LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
      (LieAlgebra.SpecialLinear.slFinTwoEquitY K) = A' := by
    ext v; simp [φ, LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply]
  have hρZ : LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V
      (LieAlgebra.SpecialLinear.slFinTwoEquitZ K) = A'' := by
    ext v; simp [φ, LieModule.toEnd_apply_apply, LieRingModule.compLieHom_apply]
  have hseg : LieModule.IsSegregatedSl2 K V :=
    isSegregatedSl2_of_isEigenspaceOrdering_equitZ (hρZ.symm ▸ hW''₀_ord)
  obtain ⟨d₀, U, U', U'', hU''_eq, hTriple⟩ :=
    exists_isBidiagonalTripleOrdering_equitableSl2 hseg
  rw [hρZ] at hU''_eq
  rw [hρX, hρY, hρZ] at hTriple
  refine ⟨A'', ⟨d₀, U, U', U'', hTriple⟩, hEquit, fun d₁ W₁ W₁' hord₁ ↦ ?_⟩
  have hPair₀ : IsBidiagonalPairOrdering A A' U (fun j ↦ U' (Fin.rev j))
      (reducedEigenval d₀) (revReducedEigenval d₀) := by
    simpa only [reducedEigenval_rev] using hTriple.toPair₁₂
  have hd₀ : d₀ = d₁ := hPair₀.diam_eq_of_ordering hord₁
  have hd₁ : d = d₁ := hord.diam_eq_of_ordering hord₁
  subst hd₀; subst hd₁
  obtain ⟨rfl, -, hU'_rev, -⟩ := hPair₀.ordering_unique hord₁
  obtain ⟨rfl, -, rfl, -⟩ := hord.ordering_unique hord₁
  have hU'_eq : U' = fun j ↦ W' (Fin.rev j) := by
    funext j
    simpa only [Fin.rev_rev] using congrFun hU'_rev (Fin.rev j)
  have hU''_W''₀ : U'' = W''₀ := by
    funext i
    rw [hU''_eq i, ← hW''₀_ord.2.1 i]
  rw [hU'_eq, hU''_W''₀] at hTriple
  refine ⟨W''₀, fun _ ↦ rfl, fun i ↦ ?_, hTriple⟩
  rw [hord.finrank_splitSubmodule (Fin.rev i), ← hord.finrank_eq_finrank_rev i]

end TripleExtension

section Witnesses

/-- Positive witness over $\mathbb{Q}$: on the three-dimensional standard module
`TauCeti.Sl2Std ℚ 2`, the equitable $\mathfrak{sl}_2(\mathbb{Q})$ generators form a reduced
bidiagonal triple. -/
theorem isReducedBidiagonalTriple_equitableSl2_sl2Std_two :
    let ρ := LieModule.toEnd ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 2)
    IsReducedBidiagonalTriple
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX ℚ))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY ℚ))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ ℚ)) :=
  isReducedBidiagonalTriple_equitableSl2 (LieModule.isSegregatedSl2_sl2Std (K := ℚ) (d := 2))

/-- Negative sharpness witness over $\mathbb{Q}$: on the unsegregated product
`TauCeti.Sl2Std ℚ 1 × TauCeti.Sl2Std ℚ 2` mixing odd and even weights, the equitable
$\mathfrak{sl}_2(\mathbb{Q})$ generators do not form a reduced bidiagonal triple. -/
theorem not_isReducedBidiagonalTriple_equitableSl2_sl2Std_one_prod_two :
    let ρ := LieModule.toEnd ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
      (TauCeti.Sl2Std ℚ 1 × TauCeti.Sl2Std ℚ 2)
    ¬ IsReducedBidiagonalTriple
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitX ℚ))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitY ℚ))
      (ρ (LieAlgebra.SpecialLinear.slFinTwoEquitZ ℚ)) :=
  mt isReducedBidiagonalTriple_equitableSl2_iff.mp
    LieModule.not_isSegregatedSl2_sl2Std_one_prod_two

end Witnesses

end PaperLib.Module.End
