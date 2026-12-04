module

public import PaperLib.Combinatorics.Enumerative.BinomialPartitionSum
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Algebra.Lie.Matrix
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Weighted.Basis
import TauCeti.RepresentationTheory.Lie.Ado.CharacteristicZero
import TauCeti.RepresentationTheory.Lie.NilpotentFaithful

/-!
# Minimal Faithful Representation Dimension and Burde's Partition Bound

This module develops the minimal faithful representation dimension $\mu(\mathfrak{g})$ of a
Lie algebra $\mathfrak{g}$ over a field $K$,
$$\mu(\mathfrak{g}) = \inf \{ d \in \mathbb{N} \mid \exists \text{ injective }
  \rho : \mathfrak{g} \to \mathfrak{gl}_d(K) \},$$
and proves Burde's weighted PBW partition bound
$\mu(\mathfrak{g}) \le p(\dim \mathfrak{g}, k)$ for every finite-dimensional nilpotent Lie
algebra of nilpotency length $k$ over an arbitrary field $K$.

## Main declarations

- `PaperLib.LieAlgebra.minFaithfulDim`: minimal faithful representation dimension over $K$, with
  `minFaithfulDim_def`, `minFaithfulDim_le_of_injective_fin`,
  `minFaithfulDim_le_finrank_of_injective`, `minFaithfulDim_le_finrank`,
  `exists_faithful_fin_rep_minFaithfulDim`,
  `exists_faithful_fin_rep_minFaithfulDim_of_charZero`,
  `exists_faithful_fin_rep_minFaithfulDim_of_isNilpotent`,
  `exists_faithful_module_finrank_eq_minFaithfulDim_of_nonempty`,
  `exists_faithful_module_finrank_eq_minFaithfulDim`,
  `exists_faithful_module_finrank_eq_minFaithfulDim_of_charZero`,
  `exists_faithful_module_finrank_eq_minFaithfulDim_of_isNilpotent`,
  `minFaithfulDim_eq_zero_of_subsingleton`, `one_le_minFaithfulDim_of_nontrivial`,
  `minFaithfulDim_congr`, and `finrank_le_minFaithfulDim_sq`.
- `PaperLib.LieAlgebra.nilpotencyLength_le_finrank`,
  `PaperLib.LieAlgebra.nilpotencyLength_eq_zero_iff_finrank_eq_zero`,
  `PaperLib.LieAlgebra.one_le_nilpotencyLength_of_nontrivial`,
  `PaperLib.LieAlgebra.nilpotencyLength_lt_finrank_of_two_le`: nilpotency length versus dimension
  for finite-dimensional nilpotent Lie algebras.
- `PaperLib.LieAlgebra.minFaithfulDim_le_binomPartitionSum`: Burde's partition bound
  $\mu(\mathfrak{g}) \le p(\dim \mathfrak{g}, k)$.
- `PaperLib.LieAlgebra.nilpotencyLength_diagonalCartan_fin_two`,
  `PaperLib.LieAlgebra.minFaithfulDim_diagonalCartan_fin_two`,
  `PaperLib.LieAlgebra.minFaithfulDim_abelian_fin_two`,
  `PaperLib.LieAlgebra.nilpotencyLength_heisenberg`,
  `PaperLib.LieAlgebra.binomPartitionSum_three_two`,
  `PaperLib.LieAlgebra.minFaithfulDim_heisenberg_le`: concrete abelian and Heisenberg witnesses
  over $\mathbb{Q}$.
-/

public section

universe u v w

namespace PaperLib.LieAlgebra

open Module LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Minimal Faithful Representation Dimension -/

/-- The minimal dimension of a faithful finite-dimensional representation of a $K$-Lie algebra
`L`, defined as the infimum of `d : ℕ` for which there exists an injective Lie homomorphism
`L →ₗ⁅K⁆ Module.End K (Fin d → K)`. When no faithful finite-dimensional representation exists,
`Nat.sInf ∅` defaults to `0`. -/
@[expose]
noncomputable def minFaithfulDim (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : ℕ :=
  sInf { d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)), Function.Injective ρ }

/-- Definitional unfolding of `PaperLib.LieAlgebra.minFaithfulDim`. -/
theorem minFaithfulDim_def (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    minFaithfulDim K L =
      sInf { d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)), Function.Injective ρ } :=
  rfl

/-- An injective representation on `Fin d → K` bounds `minFaithfulDim K L` above by `d`. -/
theorem minFaithfulDim_le_of_injective_fin {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)) (hρ : Function.Injective ρ) :
    minFaithfulDim K L ≤ d :=
  Nat.sInf_le ⟨ρ, hρ⟩

/-- Any injective representation on a finite-dimensional $K$-vector space `M` bounds
`minFaithfulDim K L` above by `Module.finrank K M`. -/
theorem minFaithfulDim_le_finrank_of_injective {K L M : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (ρ : L →ₗ⁅K⁆ Module.End K M) (hρ : Function.Injective ρ) :
    minFaithfulDim K L ≤ Module.finrank K M := by
  let e : M ≃ₗ[K] (Fin (Module.finrank K M) → K) := (Module.finBasis K M).equivFun
  exact minFaithfulDim_le_of_injective_fin (e.lieConj.toLieHom.comp ρ)
    (e.lieConj.injective.comp hρ)

/-- Any faithful finite-dimensional Lie module `M` over `L` bounds `minFaithfulDim K L` above
by `Module.finrank K M`. -/
theorem minFaithfulDim_le_finrank {K L : Type*} {M : Type w} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsFaithful K L M] :
    minFaithfulDim K L ≤ Module.finrank K M :=
  minFaithfulDim_le_finrank_of_injective (LieModule.toEnd K L M)
    LieModule.IsFaithful.injective_toEnd

/-- Whenever `L` admits at least one faithful finite-dimensional representation, it admits one on
`Fin (minFaithfulDim K L) → K`. -/
theorem exists_faithful_fin_rep_minFaithfulDim {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L]
    (hne : ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty) :
    ∃ ρ : L →ₗ⁅K⁆ Module.End K (Fin (minFaithfulDim K L) → K), Function.Injective ρ :=
  Nat.sInf_mem hne

private lemma nonempty_faithfulFinDim_of_charZero {K : Type u} {L : Type v} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [CharZero K] :
    ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty := by
  obtain ⟨V, _, _, _, ρ, hρ⟩ := TauCeti.adoCharZero K L
  let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  exact ⟨Module.finrank K V, e.lieConj.toLieHom.comp ρ, e.lieConj.injective.comp hρ⟩

private lemma nonempty_faithfulFinDim_of_isNilpotent {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty := by
  obtain ⟨N, b, w, hbracket, _, _, _, hρ, _⟩ :=
    TauCeti.exists_faithful_weightedPBWRepresentation K L
  let V := _root_.UniversalEnvelopingAlgebra K L ⧸ b.weightedPBWIdeal w hbracket N
  let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  exact ⟨Module.finrank K V, e.lieConj.toLieHom.comp (b.weightedPBWRepresentation w hbracket N),
    e.lieConj.injective.comp hρ⟩

/-- Over a field of characteristic zero, every finite-dimensional Lie algebra admits a faithful
representation on `Fin (minFaithfulDim K L) → K`. -/
theorem exists_faithful_fin_rep_minFaithfulDim_of_charZero {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [CharZero K] :
    ∃ ρ : L →ₗ⁅K⁆ Module.End K (Fin (minFaithfulDim K L) → K), Function.Injective ρ :=
  exists_faithful_fin_rep_minFaithfulDim nonempty_faithfulFinDim_of_charZero

/-- Over any field, every finite-dimensional nilpotent Lie algebra admits a faithful
representation on `Fin (minFaithfulDim K L) → K`. -/
theorem exists_faithful_fin_rep_minFaithfulDim_of_isNilpotent {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    ∃ ρ : L →ₗ⁅K⁆ Module.End K (Fin (minFaithfulDim K L) → K), Function.Injective ρ :=
  exists_faithful_fin_rep_minFaithfulDim nonempty_faithfulFinDim_of_isNilpotent

/-- Whenever `L` admits at least one faithful finite-dimensional representation, there exists a
faithful Lie module `M` of dimension `Module.finrank K M = minFaithfulDim K L`. -/
theorem exists_faithful_module_finrank_eq_minFaithfulDim_of_nonempty {K : Type u} {L : Type v}
    [Field K] [LieRing L] [LieAlgebra K L]
    (hne : ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (_ : LieRingModule L M) (_ : LieModule K L M),
      LieModule.IsFaithful K L M ∧ Module.finrank K M = minFaithfulDim K L := by
  obtain ⟨ρ, hρ⟩ := exists_faithful_fin_rep_minFaithfulDim hne
  let M : Type u := Fin (minFaithfulDim K L) → K
  let instLR : LieRingModule L M := LieRingModule.compLieHom M ρ
  let instLM : LieModule K L M := LieModule.compLieHom M ρ
  refine ⟨M, inferInstance, inferInstance, inferInstance, instLR, instLM, ?_, ?_⟩
  · refine ⟨fun x y hxy ↦ hρ (LinearMap.ext fun m ↦ ?_)⟩
    exact LinearMap.congr_fun hxy m
  · exact Module.finrank_fin_fun K

/-- For a finite-dimensional Lie algebra `L` over `K`, if `CharZero K` or `LieRing.IsNilpotent L`,
there exists a faithful finite-dimensional Lie module achieving
`Module.finrank K M = minFaithfulDim K L`. -/
theorem exists_faithful_module_finrank_eq_minFaithfulDim {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : CharZero K ∨ LieRing.IsNilpotent L) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (_ : LieRingModule L M) (_ : LieModule K L M),
      LieModule.IsFaithful K L M ∧ Module.finrank K M = minFaithfulDim K L := by
  rcases h with hchar | hnilp
  · have : CharZero K := hchar
    exact exists_faithful_module_finrank_eq_minFaithfulDim_of_nonempty
      nonempty_faithfulFinDim_of_charZero
  · have : LieRing.IsNilpotent L := hnilp
    exact exists_faithful_module_finrank_eq_minFaithfulDim_of_nonempty
      nonempty_faithfulFinDim_of_isNilpotent

/-- Specialization of `exists_faithful_module_finrank_eq_minFaithfulDim` to characteristic zero. -/
theorem exists_faithful_module_finrank_eq_minFaithfulDim_of_charZero {K : Type u} {L : Type v}
    [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [CharZero K] :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (_ : LieRingModule L M) (_ : LieModule K L M),
      LieModule.IsFaithful K L M ∧ Module.finrank K M = minFaithfulDim K L :=
  exists_faithful_module_finrank_eq_minFaithfulDim (Or.inl inferInstance)

/-- Specialization of `exists_faithful_module_finrank_eq_minFaithfulDim` to nilpotent Lie
algebras over any field. -/
theorem exists_faithful_module_finrank_eq_minFaithfulDim_of_isNilpotent {K : Type u} {L : Type v}
    [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (_ : LieRingModule L M) (_ : LieModule K L M),
      LieModule.IsFaithful K L M ∧ Module.finrank K M = minFaithfulDim K L :=
  exists_faithful_module_finrank_eq_minFaithfulDim (Or.inr inferInstance)

/-- The zero Lie algebra has minimal faithful representation dimension `0`. -/
@[simp]
theorem minFaithfulDim_eq_zero_of_subsingleton {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [Subsingleton L] :
    minFaithfulDim K L = 0 :=
  Nat.eq_zero_of_le_zero <|
    minFaithfulDim_le_of_injective_fin (0 : L →ₗ⁅K⁆ Module.End K (Fin 0 → K))
      (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Every nontrivial Lie algebra admitting a faithful finite-dimensional representation has
`1 ≤ minFaithfulDim K L`. -/
theorem one_le_minFaithfulDim_of_nontrivial {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Nontrivial L]
    (hne : ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty) :
    1 ≤ minFaithfulDim K L := by
  obtain ⟨ρ, hρ⟩ := exists_faithful_fin_rep_minFaithfulDim hne
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hsub : Subsingleton (Fin (minFaithfulDim K L) → K) := by
    rw [h0]
    infer_instance
  exact not_subsingleton L hρ.subsingleton

/-- Minimal faithful representation dimension is invariant under Lie algebra isomorphism. -/
theorem minFaithfulDim_congr {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') :
    minFaithfulDim K L = minFaithfulDim K L' := by
  simp only [minFaithfulDim_def]
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.comp e.symm.toLieHom, hρ.comp e.symm.injective⟩
  · rintro ⟨ρ', hρ'⟩
    exact ⟨ρ'.comp e.toLieHom, hρ'.comp e.injective⟩

/-- If `L` admits a faithful finite-dimensional representation, then
`Module.finrank K L ≤ minFaithfulDim K L ^ 2` (in particular, `L` is finite-dimensional). -/
theorem finrank_le_minFaithfulDim_sq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hne : ({ d : ℕ | ∃ (ρ : L →ₗ⁅K⁆ Module.End K (Fin d → K)),
      Function.Injective ρ }).Nonempty) :
    Module.finrank K L ≤ minFaithfulDim K L ^ 2 := by
  obtain ⟨ρ, hρ⟩ := exists_faithful_fin_rep_minFaithfulDim hne
  have hle := LinearMap.finrank_le_finrank_of_injective (f := ρ.toLinearMap) hρ
  rwa [Module.finrank_linearMap, Module.finrank_fin_fun, ← pow_two] at hle

/-! ### Nilpotency Length vs Dimension -/

private lemma lowerCentralSeries_strictAnti_lt_nilpotencyLength {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] {m : ℕ}
    (hm : m < LieModule.nilpotencyLength L L) :
    LieModule.lowerCentralSeries R L L (m + 1) < LieModule.lowerCentralSeries R L L m := by
  refine lt_of_le_of_ne (LieModule.antitone_lowerCentralSeries R L L (Nat.le_succ m)) fun heq ↦ ?_
  have hconst : ∀ t : ℕ,
      LieModule.lowerCentralSeries R L L (m + t) = LieModule.lowerCentralSeries R L L m := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← Nat.add_assoc, LieModule.lowerCentralSeries_succ, ih,
        ← LieModule.lowerCentralSeries_succ, heq]
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent R L L
  have hbot : LieModule.lowerCentralSeries R L L m = ⊥ := by
    rcases le_or_gt N m with hNm | hmN
    · exact le_bot_iff.mp (hN ▸ LieModule.antitone_lowerCentralSeries R L L hNm)
    · have hsub : m + (N - m) = N := by omega
      calc
        LieModule.lowerCentralSeries R L L m
          = LieModule.lowerCentralSeries R L L (m + (N - m)) := (hconst (N - m)).symm
        _ = LieModule.lowerCentralSeries R L L N := by rw [hsub]
        _ = ⊥ := hN
  have hbotZ : LieModule.lowerCentralSeries ℤ L L m = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj]
    ext x
    simp only [LieSubmodule.mem_toSubmodule, LieSubmodule.mem_bot]
    have hset := Set.ext_iff.mp (LieModule.coe_lowerCentralSeries_eq_int R L L m) x
    change x ∈ LieModule.lowerCentralSeries R L L m ↔ x ∈ LieModule.lowerCentralSeries ℤ L L m
      at hset
    rw [← hset, hbot, LieSubmodule.mem_bot]
  have hle : LieModule.nilpotencyLength L L ≤ m := Nat.sInf_le hbotZ
  omega

private lemma finrank_lowerCentralSeries_add_le {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] (m : ℕ)
    (hm : m ≤ LieModule.nilpotencyLength L L) :
    Module.finrank K (LieModule.lowerCentralSeries K L L m) + m ≤ Module.finrank K L := by
  induction m with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero, ← LieSubmodule.finrank_toSubmodule,
      LieSubmodule.top_toSubmodule, finrank_top, add_zero]
  | succ m ih =>
    have hm_lt : m < LieModule.nilpotencyLength L L := by omega
    have hlt := lowerCentralSeries_strictAnti_lt_nilpotencyLength (R := K) hm_lt
    have hltSub :
        (LieModule.lowerCentralSeries K L L (m + 1)).toSubmodule <
          (LieModule.lowerCentralSeries K L L m).toSubmodule :=
      lt_of_le_of_ne hlt.le fun h ↦ hlt.ne (LieSubmodule.toSubmodule_injective h)
    have hfr := Submodule.finrank_lt_finrank_of_lt hltSub
    have hih := ih (by omega)
    simp only [LieSubmodule.finrank_toSubmodule] at hfr
    omega

/-- The nilpotency length of a finite-dimensional nilpotent Lie algebra is at most its
dimension. -/
theorem nilpotencyLength_le_finrank {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    LieModule.nilpotencyLength L L ≤ Module.finrank K L := by
  have h := finrank_lowerCentralSeries_add_le (K := K) (L := L)
    (LieModule.nilpotencyLength L L) le_rfl
  omega

/-- A finite-dimensional nilpotent Lie algebra has nilpotency length `0` if and only if its
dimension is `0`. -/
theorem nilpotencyLength_eq_zero_iff_finrank_eq_zero {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    LieModule.nilpotencyLength L L = 0 ↔ Module.finrank K L = 0 :=
  (LieModule.nilpotencyLength_eq_zero_iff (L := L) (M := L)).trans
    (Module.finrank_eq_zero_iff_of_free K L).symm

/-- Every nontrivial nilpotent Lie algebra has nilpotency length at least `1`. -/
theorem one_le_nilpotencyLength_of_nontrivial {L : Type*} [LieRing L] [LieRing.IsNilpotent L]
    [Nontrivial L] :
    1 ≤ LieModule.nilpotencyLength L L :=
  Nat.pos_of_ne_zero fun h ↦
    not_subsingleton L ((LieModule.nilpotencyLength_eq_zero_iff (L := L) (M := L)).mp h)

/-- For every nilpotent Lie algebra of dimension at least `2`, the nilpotency length is strictly
less than the dimension. -/
theorem nilpotencyLength_lt_finrank_of_two_le {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] (hdim : 2 ≤ Module.finrank K L) :
    LieModule.nilpotencyLength L L < Module.finrank K L := by
  set k := LieModule.nilpotencyLength L L
  by_cases hk : k ≤ 1
  · omega
  · have hk2 : 2 ≤ k := by omega
    let C1 : LieIdeal K L := LieModule.lowerCentralSeries K L L 1
    let C2 : LieIdeal K L := LieModule.lowerCentralSeries K L L 2
    have hq : 2 ≤ Module.finrank K (L ⧸ C1.toSubmodule) := by
      by_contra hqle
      have hq1 : Module.finrank K (L ⧸ C1.toSubmodule) ≤ 1 := by omega
      obtain ⟨q₀, hspan⟩ := finrank_le_one_iff.mp hq1
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective C1.toSubmodule q₀
      have hdecomp : ∀ u : L, ∃ c : K, u - c • x ∈ C1 := by
        intro u
        obtain ⟨c, hc⟩ := hspan (Submodule.Quotient.mk u)
        refine ⟨c, ?_⟩
        rw [← hx, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
        simpa [LieSubmodule.mem_toSubmodule] using hc
      have hlie_mem : ∀ u v : L, ⁅u, v⁆ ∈ C2 := by
        intro u v
        obtain ⟨a, ha⟩ := hdecomp u
        obtain ⟨b, hb⟩ := hdecomp v
        set u₁ := u - a • x
        set v₁ := v - b • x
        have hu : u = u₁ + a • x := by simp [u₁]
        have hv : v = v₁ + b • x := by simp [v₁]
        rw [hu, hv, add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, lie_self,
          smul_zero, smul_zero, add_zero]
        have h11 : ⁅u₁, v₁⁆ ∈ C2 := by
          rw [show C2 = ⁅(⊤ : LieIdeal K L), C1⁆ from LieModule.lowerCentralSeries_succ K L L 1]
          exact LieSubmodule.lie_mem_lie trivial hb
        have h1x : ⁅u₁, x⁆ ∈ C2 := by
          rw [← lie_skew u₁ x]
          refine C2.neg_mem ?_
          rw [show C2 = ⁅(⊤ : LieIdeal K L), C1⁆ from LieModule.lowerCentralSeries_succ K L L 1]
          exact LieSubmodule.lie_mem_lie trivial ha
        have hx1 : ⁅x, v₁⁆ ∈ C2 := by
          rw [show C2 = ⁅(⊤ : LieIdeal K L), C1⁆ from LieModule.lowerCentralSeries_succ K L L 1]
          exact LieSubmodule.lie_mem_lie trivial hb
        exact C2.add_mem (C2.add_mem h11 (C2.smul_mem b h1x)) (C2.smul_mem a hx1)
      have hC1_le_C2 : C1 ≤ C2 := by
        rw [← LieSubmodule.toSubmodule_le_toSubmodule,
          show C1 = ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ from
            LieModule.lowerCentralSeries_succ K L L 0,
          LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
        rintro _ ⟨u, -, v, -, rfl⟩
        exact hlie_mem u v
      have hlt12 : C2 < C1 := lowerCentralSeries_strictAnti_lt_nilpotencyLength (R := K) (m := 1)
        (by omega)
      exact hlt12.not_ge hC1_le_C2
    have hchain : ∀ m, 1 ≤ m → m ≤ k →
        Module.finrank K (LieModule.lowerCentralSeries K L L m) + (m - 1) ≤
          Module.finrank K C1 := by
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm1 with h1 | hm2
        · cases h1
          simp [C1]
        · have hm_lt : m < LieModule.nilpotencyLength L L := by omega
          have hlt := lowerCentralSeries_strictAnti_lt_nilpotencyLength (R := K) (m := m) hm_lt
          have hltSub :
              (LieModule.lowerCentralSeries K L L (m + 1)).toSubmodule <
                (LieModule.lowerCentralSeries K L L m).toSubmodule :=
            lt_of_le_of_ne hlt.le fun h ↦ hlt.ne (LieSubmodule.toSubmodule_injective h)
          have hfr := Submodule.finrank_lt_finrank_of_lt hltSub
          have hih := ih (by omega) (by omega)
          simp only [LieSubmodule.finrank_toSubmodule] at hfr
          omega
    have hkC1 := hchain k (by omega) le_rfl
    have hsplit := Submodule.finrank_quotient_add_finrank C1.toSubmodule
    rw [LieSubmodule.finrank_toSubmodule] at hsplit
    omega

/-! ### Burde's Partition Bound -/

/-- **Burde's partition bound for nilpotent Lie algebras**: for every finite-dimensional
nilpotent Lie algebra `L` over an arbitrary field `K`,
`minFaithfulDim K L ≤`
`PaperLib.Nat.binomPartitionSum (Module.finrank K L) (LieModule.nilpotencyLength L L)`. -/
theorem minFaithfulDim_le_binomPartitionSum {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] :
    minFaithfulDim K L ≤
      PaperLib.Nat.binomPartitionSum (Module.finrank K L) (LieModule.nilpotencyLength L L) := by
  cases hk : LieModule.nilpotencyLength L L with
  | zero =>
    have hsub : Subsingleton L :=
      (LieModule.nilpotencyLength_eq_zero_iff (L := L) (M := L)).mp hk
    simp [minFaithfulDim_eq_zero_of_subsingleton]
  | succ k' =>
    set k := k' + 1
    have hbot : LieModule.lowerCentralSeries K L L k = ⊥ :=
      ((LieModule.nilpotencyLength_eq_succ_iff K L L k').mp hk).1
    obtain ⟨b, w, hw, hmem⟩ := TauCeti.exists_basis_weight_of_antitone
      (fun m ↦ (LieModule.lowerCentralSeries K L L m).toSubmodule)
      (fun _ _ h ↦ LieModule.antitone_lowerCentralSeries K L L h)
      (by simp) k (by simp [hbot])
    have hmem' : ∀ m x, x ∈ LieModule.lowerCentralSeries K L L m ↔
        ∀ i, w i ≤ m → b.repr x i = 0 := fun m x ↦ by
      simpa using hmem m x
    have hbracket : ∀ i j l, w l < w i + w j → b.repr ⁅b i, b j⁆ l = 0 :=
      b.repr_lie_eq_zero_of_weight_lt w hmem'
    have hlt : ∀ i, w i < k + 1 := fun i ↦ Nat.lt_succ_of_le (hw i).2
    have hpos : ∀ i, 0 < w i := fun i ↦ (hw i).1
    let U := _root_.UniversalEnvelopingAlgebra K L
    let J := b.weightedPBWIdeal w hbracket
    have hfin : Module.Finite K (U ⧸ J (k + 1)) :=
      b.moduleFinite_quotient_weightedPBWIdeal w hbracket hpos (k + 1)
    have hinj : Function.Injective (b.weightedPBWRepresentation w hbracket (k + 1)) :=
      b.weightedPBWRepresentation_injective w hbracket (k + 1) hlt
    have hdim_le : minFaithfulDim K L ≤ Module.finrank K (U ⧸ J (k + 1)) :=
      minFaithfulDim_le_finrank_of_injective (b.weightedPBWRepresentation w hbracket (k + 1)) hinj
    have hqb := b.weightedPBWQuotientBasis w hbracket (k + 1)
    have hfr_eq : Module.finrank K (U ⧸ J (k + 1)) =
        Nat.card {m : Fin (Module.finrank K L) →₀ ℕ // Finsupp.weight w m < k + 1} :=
      Module.finrank_eq_nat_card_basis hqb
    have hcard_eq :
        Nat.card {m : Fin (Module.finrank K L) →₀ ℕ // Finsupp.weight w m < k + 1} =
          Nat.card {m : Fin (Module.finrank K L) →₀ ℕ // Finsupp.weight w m ≤ k} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun m ↦ Nat.lt_succ_iff)
    have hrep : ∀ s, 1 ≤ s → s ≤ k → ∃ i, w i = s := by
      intro s hs1 hsk
      have hltC : LieModule.lowerCentralSeries K L L s <
          LieModule.lowerCentralSeries K L L (s - 1) := by
        have h := lowerCentralSeries_strictAnti_lt_nilpotencyLength (R := K) (L := L)
          (m := s - 1) (by omega)
        rwa [Nat.sub_add_cancel hs1] at h
      obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hltC
      rw [hmem'] at hx1 hx2
      push Not at hx2
      obtain ⟨i, hwis, hne⟩ := hx2
      have hnot : ¬ w i ≤ s - 1 := fun hle ↦ hne (hx1 i hle)
      exact ⟨i, by omega⟩
    have hbound :=
      PaperLib.Nat.card_weighted_finsupp_le_binomPartitionSum (Nat.succ_pos k') w hw hrep
    exact hdim_le.trans ((hfr_eq.trans hcard_eq).symm ▸ hbound)

/-! ### Concrete Abelian and Heisenberg Witnesses -/

/-- The 2-dimensional diagonal Cartan subalgebra over `ℚ` has nilpotency length `1`. -/
theorem nilpotencyLength_diagonalCartan_fin_two :
    LieModule.nilpotencyLength (TauCeti.diagonalCartan ℚ (Fin 2))
      (TauCeti.diagonalCartan ℚ (Fin 2)) = 1 := by
  have hne : (TauCeti.diagonalCartanBasis ℚ (Fin 2) 0 : TauCeti.diagonalCartan ℚ (Fin 2)) ≠ 0 :=
    (TauCeti.diagonalCartanBasis ℚ (Fin 2)).ne_zero 0
  have : Nontrivial (TauCeti.diagonalCartan ℚ (Fin 2)) := ⟨⟨_, 0, hne⟩⟩
  exact (LieModule.nilpotencyLength_eq_one_iff (L := TauCeti.diagonalCartan ℚ (Fin 2))
    (M := TauCeti.diagonalCartan ℚ (Fin 2))).mpr inferInstance

/-- Exact minimal faithful representation dimension of the 2-dimensional diagonal Cartan
subalgebra over `ℚ`: `minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 2`. -/
theorem minFaithfulDim_diagonalCartan_fin_two :
    minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 2 := by
  have hle : minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) ≤ 2 := by
    have h2 : minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) ≤
        Module.finrank ℚ (Fin 2 → ℚ) :=
      minFaithfulDim_le_finrank (K := ℚ) (L := TauCeti.diagonalCartan ℚ (Fin 2)) (M := Fin 2 → ℚ)
    simpa [Module.finrank_fin_fun] using h2
  have hsq : 2 ≤ minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) ^ 2 := by
    have h := finrank_le_minFaithfulDim_sq (K := ℚ) (L := TauCeti.diagonalCartan ℚ (Fin 2))
      nonempty_faithfulFinDim_of_isNilpotent
    rwa [TauCeti.finrank_diagonalCartan, Fintype.card_fin] at h
  rcases (by omega : minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 0 ∨
      minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 1 ∨
      minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 2) with h0 | h1 | h2
  · simp [h0] at hsq
  · simp [h1] at hsq
  · exact h2

/-- Concrete 2-dimensional abelian witness (`TauCeti.diagonalCartan ℚ (Fin 2)`):
dimension `2`, nilpotency length `1`, and `minFaithfulDim ≤ 3` (in fact `= 2`). -/
theorem minFaithfulDim_abelian_fin_two :
    Module.finrank ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 2 ∧
      LieModule.nilpotencyLength (TauCeti.diagonalCartan ℚ (Fin 2))
        (TauCeti.diagonalCartan ℚ (Fin 2)) = 1 ∧
      minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) ≤ 3 := by
  have hfin : Module.finrank ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) = 2 := by
    rw [TauCeti.finrank_diagonalCartan, Fintype.card_fin]
  have hnil : LieModule.nilpotencyLength (TauCeti.diagonalCartan ℚ (Fin 2))
      (TauCeti.diagonalCartan ℚ (Fin 2)) = 1 :=
    nilpotencyLength_diagonalCartan_fin_two
  have hle : minFaithfulDim ℚ (TauCeti.diagonalCartan ℚ (Fin 2)) ≤ 3 := by
    rw [minFaithfulDim_diagonalCartan_fin_two]
    omega
  exact ⟨hfin, hnil, hle⟩

/-- Over any nontrivial commutative ring, the three-dimensional Heisenberg Lie algebra has
nilpotency length `2`. -/
theorem nilpotencyLength_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    LieModule.nilpotencyLength (TauCeti.heisenberg R) (TauCeti.heisenberg R) = 2 := by
  rw [LieModule.nilpotencyLength_eq_succ_iff R]
  refine ⟨TauCeti.lowerCentralSeries_heisenberg_two R, fun hbot ↦ ?_⟩
  have hzmem : TauCeti.heisenbergZ R ∈
      (LieModule.lowerCentralSeries R (TauCeti.heisenberg R)
        (TauCeti.heisenberg R) 1).toSubmodule := by
    rw [TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hzmem
  exact TauCeti.heisenbergZ_ne_zero (R := R) hzmem

/-- Exact evaluation `PaperLib.Nat.binomPartitionSum 3 2 = 7`. -/
theorem binomPartitionSum_three_two : PaperLib.Nat.binomPartitionSum 3 2 = 7 := by
  rw [← PaperLib.Nat.binomPartitionSumCompute_eq]
  decide

/-- Concrete witness on the three-dimensional Heisenberg Lie algebra `TauCeti.heisenberg ℚ`:
dimension `3`, nilpotency length `2`, `minFaithfulDim ≤ 3`, and
`minFaithfulDim ≤ PaperLib.Nat.binomPartitionSum 3 2 = 7`. -/
theorem minFaithfulDim_heisenberg_le :
    Module.finrank ℚ (TauCeti.heisenberg ℚ) = 3 ∧
      LieModule.nilpotencyLength (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ) = 2 ∧
      minFaithfulDim ℚ (TauCeti.heisenberg ℚ) ≤ 3 ∧
      minFaithfulDim ℚ (TauCeti.heisenberg ℚ) ≤ PaperLib.Nat.binomPartitionSum 3 2 ∧
      PaperLib.Nat.binomPartitionSum 3 2 = 7 := by
  have hfin : Module.finrank ℚ (TauCeti.heisenberg ℚ) = 3 := TauCeti.finrank_heisenberg ℚ
  have hnil : LieModule.nilpotencyLength (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ) = 2 :=
    nilpotencyLength_heisenberg ℚ
  have h3 : minFaithfulDim ℚ (TauCeti.heisenberg ℚ) ≤ 3 := by
    have hle := minFaithfulDim_le_finrank (K := ℚ) (L := TauCeti.heisenberg ℚ) (M := Fin 3 → ℚ)
    simpa [Module.finrank_fin_fun] using hle
  have hburde :
      minFaithfulDim ℚ (TauCeti.heisenberg ℚ) ≤ PaperLib.Nat.binomPartitionSum 3 2 := by
    have h := minFaithfulDim_le_binomPartitionSum (K := ℚ) (L := TauCeti.heisenberg ℚ)
    rwa [hfin, hnil] at h
  exact ⟨hfin, hnil, h3, hburde, binomPartitionSum_three_two⟩

end PaperLib.LieAlgebra
