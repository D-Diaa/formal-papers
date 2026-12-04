module

public import PaperLib.RepresentationTheory.VirasoroModule.DixmierSchur
public import PaperLib.RepresentationTheory.VirasoroModule.Subalgebra
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Whittaker Pairs, Quotient Local-Finiteness Propagation, and Virasoro Positive Subalgebras

This module formalizes `LieModule.IsLocallyFinite`, `LieModule.IsLocallyNilpotent`,
`LieAlgebra.IsQuasiNilpotent`, `LieModule.InWhittakerCat` (`𝔚_𝔫`),
`LieModule.IsLocallyInWhittakerCat` (`𝔚_𝔫^𝔤`), `LieSubalgebra.IsWhittakerPair`, and
quotient local-finiteness propagation: when `𝔤 / 𝔫` is `𝔫`-locally finite, the `𝔫`-locally
finite vectors in any `𝔤`-module form a `𝔤`-submodule, so any irreducible `𝔤`-module containing a
nonzero finite-dimensional `𝔫`-submodule is `𝔫`-locally finite.

Specializing to any Lie subalgebra `𝔫 ⊆ 𝔙_+^{(0)}` containing `𝔙_+^{(k)}` (`k : ℕ`), we prove that
every finite-codimension ideal of `𝔫` contains `𝔙_+^{(m)}` for some `m ≥ k`, every
finite-dimensional `𝔫`-module lies in `𝔚_𝔫` (`𝔉_𝔫 = 𝔚_𝔫`), and `(𝔙, 𝔫)` is a Whittaker pair.

## Main declarations

* `LieModule.IsLocallyFinite`, `LieModule.IsLocallyNilpotent`, `LieAlgebra.IsQuasiNilpotent`,
  `LieModule.InWhittakerCat`, `LieModule.IsLocallyInWhittakerCat`,
  `LieSubalgebra.IsWhittakerPair`.
* `LieSubalgebra.locallyFiniteSubmodule`, `LieModule.isLocallyFinite_of_exists_finite_submodule`,
  `VirasoroAlgebra.isLocallyFinite_posTail_of_exists_finite_submodule`.
* `VirasoroAlgebra.exists_posTail_le_of_finite_codim_ideal`,
  `VirasoroAlgebra.inWhittakerCat_iff_finite`, `VirasoroAlgebra.isWhittakerPair_of_posTail_le`.
-/

public section

section WhittakerDefinitions

/-- A Lie module `M` over `L` is `R`-locally finite when every element generates an `R`-finite
`L`-submodule `lieSpan R L {m}`. -/
def LieModule.IsLocallyFinite (R L M : Type*) [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop :=
  ∀ m : M, Module.Finite R (LieSubmodule.lieSpan R L {m})

theorem LieModule.isLocallyFinite_def (R L M : Type*) [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] :
    LieModule.IsLocallyFinite R L M ↔
      ∀ m : M, Module.Finite R (LieSubmodule.lieSpan R L {m}) := Iff.rfl

/-- Any subsingleton Lie module is trivially locally finite. -/
@[simp] theorem LieModule.isLocallyFinite_of_subsingleton {R L M : Type*} [CommRing R]
    [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [Subsingleton M] : LieModule.IsLocallyFinite R L M :=
  fun _ ↦ inferInstance

/-- Over a field `K`, `LieModule.IsLocallyFinite K L M` holds iff every element belongs to some
finite-dimensional `L`-submodule. -/
theorem LieModule.isLocallyFinite_iff_exists_finite_submodule {K L M : Type*} [Field K]
    [LieRing L] [AddCommGroup M] [Module K M] [LieRingModule L M] :
    LieModule.IsLocallyFinite K L M ↔
      ∀ m : M, ∃ X : LieSubmodule K L M, m ∈ X ∧ Module.Finite K X := by
  rw [LieModule.isLocallyFinite_def]
  refine ⟨fun h m ↦ ⟨_, LieSubmodule.subset_lieSpan (Set.mem_singleton m), h m⟩, fun h m ↦ ?_⟩
  obtain ⟨X, hmX, _⟩ := h m
  have hle : (LieSubmodule.lieSpan K L {m} : Submodule K M) ≤ X.toSubmodule :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmX)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- A Lie algebra `L` acts locally nilpotently on `M` when for every `m : M` there is `n : ℕ`
such that every `n`-fold bracket `⁅x₁, ⁅x₂, …, ⁅x_n, m⁆…⁆⁆` vanishes (`L^n m = 0`). -/
def LieModule.IsLocallyNilpotent (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] : Prop :=
  ∀ m : M, ∃ n : ℕ, ∀ l : List L, l.length = n →
    l.foldr (fun x v ↦ LieModule.toEnd R L M x v) m = 0

theorem LieModule.isLocallyNilpotent_def (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieModule.IsLocallyNilpotent R L M ↔
      ∀ m : M, ∃ n : ℕ, ∀ l : List L, l.length = n → l.foldr (fun x v ↦ ⁅x, v⁆) m = 0 := Iff.rfl

/-- If `L` acts locally nilpotently on `M`, every individual element `x : L` acts locally
nilpotently (`∃ n, (toEnd x ^ n) m = 0`). -/
theorem LieModule.IsLocallyNilpotent.exists_pow_toEnd_eq_zero {R L M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (h : LieModule.IsLocallyNilpotent R L M) (x : L) (m : M) :
    ∃ n : ℕ, (LieModule.toEnd R L M x ^ n) m = 0 := by
  obtain ⟨n, hn⟩ := h m
  refine ⟨n, ?_⟩
  have hrep : ∀ k : ℕ, (LieModule.toEnd R L M x ^ k) m =
      (List.replicate k x).foldr (fun y v ↦ ⁅y, v⁆) m := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, List.replicate_succ, List.foldr_cons,
        LieModule.toEnd_apply_apply]
  rw [hrep n]
  exact hn (List.replicate n x) List.length_replicate

/-- A Lie algebra `N` over a field `K` is quasi-nilpotent when its lower central series
`N_0 ⊇ N_1 ⊇ ⋯` has zero intersection and each `N_i` has finite codimension in `N`. -/
def LieAlgebra.IsQuasiNilpotent (K N : Type*) [Field K] [LieRing N] [LieAlgebra K N] : Prop :=
  (⨅ i : ℕ, LieModule.lowerCentralSeries K N N i) = ⊥ ∧
    ∀ i : ℕ, Module.Finite K (N ⧸ (LieModule.lowerCentralSeries K N N i).toSubmodule)

theorem LieAlgebra.isQuasiNilpotent_def (K N : Type*) [Field K] [LieRing N] [LieAlgebra K N] :
    LieAlgebra.IsQuasiNilpotent K N ↔
      (⨅ i : ℕ, LieModule.lowerCentralSeries K N N i) = ⊥ ∧
        ∀ i : ℕ, Module.Finite K (N ⧸ (LieModule.lowerCentralSeries K N N i).toSubmodule) :=
  Iff.rfl

/-- Membership in the category `𝔚_𝔫`: `V` is finite-dimensional over `K` and annihilated by some
term `N_i` (`i ≥ 1`) of the lower central series of `N`. -/
def LieModule.InWhittakerCat (K N V : Type*) [Field K] [LieRing N] [LieAlgebra K N]
    [AddCommGroup V] [Module K V] [LieRingModule N V] : Prop :=
  Module.Finite K V ∧ ∃ i ≥ 1, ∀ x ∈ LieModule.lowerCentralSeries K N N i, ∀ v : V, ⁅x, v⁆ = 0

theorem LieModule.inWhittakerCat_def (K N V : Type*) [Field K] [LieRing N] [LieAlgebra K N]
    [AddCommGroup V] [Module K V] [LieRingModule N V] :
    LieModule.InWhittakerCat K N V ↔
      Module.Finite K V ∧
        ∃ i ≥ 1, ∀ x ∈ LieModule.lowerCentralSeries K N N i, ∀ v : V, ⁅x, v⁆ = 0 := Iff.rfl

/-- Local membership in `𝔚_𝔫`: every vector `v : V` belongs to an `N`-submodule `X ≤ V`
satisfying `LieModule.InWhittakerCat K N X`. For a `G`-module `V` with `N : LieSubalgebra K G`,
this defines the Whittaker category `𝔚_𝔫^𝔤`. -/
def LieModule.IsLocallyInWhittakerCat (K N V : Type*) [Field K] [LieRing N] [LieAlgebra K N]
    [AddCommGroup V] [Module K V] [LieRingModule N V] : Prop :=
  ∀ v : V, ∃ X : LieSubmodule K N V, v ∈ X ∧ LieModule.InWhittakerCat K N X

theorem LieModule.isLocallyInWhittakerCat_def (K N V : Type*) [Field K] [LieRing N]
    [LieAlgebra K N] [AddCommGroup V] [Module K V] [LieRingModule N V] :
    LieModule.IsLocallyInWhittakerCat K N V ↔
      ∀ v : V, ∃ X : LieSubmodule K N V, v ∈ X ∧ LieModule.InWhittakerCat K N X := Iff.rfl

/-- A pair `(G, N)` (`N : LieSubalgebra K G`) is a Whittaker pair when `N` is quasi-nilpotent
and the adjoint quotient `G ⧸ N.toLieSubmodule` satisfies `IsLocallyInWhittakerCat K N`. -/
def LieSubalgebra.IsWhittakerPair {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) : Prop :=
  LieAlgebra.IsQuasiNilpotent K N ∧
    LieModule.IsLocallyInWhittakerCat K N (G ⧸ N.toLieSubmodule)

theorem LieSubalgebra.isWhittakerPair_def {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    (N : LieSubalgebra K G) :
    N.IsWhittakerPair ↔
      LieAlgebra.IsQuasiNilpotent K N ∧
        LieModule.IsLocallyInWhittakerCat K N (G ⧸ N.toLieSubmodule) := Iff.rfl

end WhittakerDefinitions

section QuotientPropagation

/-- **Quotient local-finiteness submodule**: when `G ⧸ H.toLieSubmodule` is `H`-locally
finite, the `H`-locally finite vectors in any `G`-module `V` form a `G`-submodule of `V`. -/
noncomputable def LieSubalgebra.locallyFiniteSubmodule {K G V : Type*} [Field K]
    [LieRing G] [LieAlgebra K G] (H : LieSubalgebra K G)
    (hGH : LieModule.IsLocallyFinite K H (G ⧸ H.toLieSubmodule))
    [AddCommGroup V] [Module K V] [LieRingModule G V] [LieModule K G V] :
    LieSubmodule K G V where
  carrier := {v : V | ∃ X : LieSubmodule K H V, v ∈ X ∧ Module.Finite K X}
  zero_mem' := ⟨⊥, LieSubmodule.zero_mem ⊥, inferInstance⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    obtain ⟨X₁, h₁, hfin₁⟩ := hv₁
    obtain ⟨X₂, h₂, hfin₂⟩ := hv₂
    have hfg₁ : X₁.toSubmodule.FG := Module.Finite.iff_fg.mp hfin₁
    have hfg₂ : X₂.toSubmodule.FG := Module.Finite.iff_fg.mp hfin₂
    have hsup : Module.Finite K (X₁ ⊔ X₂ : LieSubmodule K H V) :=
      Module.Finite.iff_fg.mpr (hfg₁.sup hfg₂)
    exact ⟨X₁ ⊔ X₂, Submodule.add_mem_sup h₁ h₂, hsup⟩
  smul_mem' r v hv := by
    obtain ⟨X, hvX, hfin⟩ := hv
    exact ⟨X, X.smul_mem r hvX, hfin⟩
  lie_mem {x v} hv := by
    classical
    obtain ⟨X, hvX, hfinX⟩ := hv
    let π := LieSubmodule.Quotient.mk' H.toLieSubmodule
    let q := π x
    let Q := LieSubmodule.lieSpan K H {q}
    have _ : Module.Finite K Q := hGH q
    let bQ := Module.Basis.ofVectorSpace K Q
    have _ : Finite (Module.Basis.ofVectorSpaceIndex K Q) := Module.Finite.finite_basis bQ
    let _ : Fintype (Module.Basis.ofVectorSpaceIndex K Q) := Fintype.ofFinite _
    let y : Module.Basis.ofVectorSpaceIndex K Q → G := fun i ↦ Quot.out (bQ i).1
    have hy : ∀ i, π (y i) = (bQ i).1 := fun i ↦ Quot.out_eq (bQ i).1
    let sec : Q →ₗ[K] G := bQ.constr K y
    have hπ_sec : ∀ z : Q, π (sec z) = z.1 := by
      have hlin : π.toLinearMap.comp sec = Q.toSubmodule.subtype :=
        bQ.ext fun i ↦ by
          rw [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap]; simp [sec, hy i]; rfl
      exact fun z ↦ LinearMap.congr_fun hlin z
    let Ssub : Submodule K V :=
      X.toSubmodule ⊔ ⨆ i, X.toSubmodule.map (LieModule.toEnd K G V (y i))
    have hfgX : X.toSubmodule.FG := Module.Finite.iff_fg.mp hfinX
    have hfinS : Module.Finite K Ssub :=
      Module.Finite.iff_fg.mpr (hfgX.sup (Submodule.fg_iSup _ fun i ↦ hfgX.map _))
    have hsec_mem : ∀ z : Q, ∀ w ∈ X, ⁅sec z, w⁆ ∈ Ssub := by
      intro z w hw
      have hz_eq : sec z = ∑ i, bQ.repr z i • y i := by
        conv_lhs => rw [← bQ.sum_repr z, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; simp [sec]
      rw [hz_eq, sum_lie]
      refine Ssub.sum_mem fun i _ ↦ ?_
      rw [smul_lie]
      exact Ssub.smul_mem (bQ.repr z i)
        (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨w, hw, rfl⟩))
    let Y : LieSubmodule K H V :=
      { __ := Ssub
        lie_mem := by
          intro u m hm
          change ⁅(u : G), m⁆ ∈ Ssub
          rcases Submodule.mem_sup.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          rw [lie_add]
          refine Ssub.add_mem (Submodule.mem_sup_left (X.lie_mem hm₁)) ?_
          have hiSup : ⨆ i, X.toSubmodule.map (LieModule.toEnd K G V (y i)) ≤
              Ssub.comap (LieModule.toEnd K G V (u : G)) := by
            refine iSup_le fun i ↦ ?_
            rintro _ ⟨w, hw, rfl⟩
            change ⁅(u : G), ⁅y i, w⁆⁆ ∈ Ssub
            rw [leibniz_lie]
            refine Ssub.add_mem ?_ ?_
            · have hdiff_ker : π (⁅(u : G), y i⁆ - sec ⁅u, bQ i⁆) = 0 := by
                rw [map_sub, hπ_sec ⁅u, bQ i⁆]
                change ⁅u, π (y i)⁆ - (⁅u, bQ i⁆ : Q).1 = 0
                rw [hy i]; exact sub_self _
              have hdiff_H : ⁅(u : G), y i⁆ - sec ⁅u, bQ i⁆ ∈ H := by
                rwa [← H.mem_toLieSubmodule, ← LieSubmodule.Quotient.mk_eq_zero]
              have hsplit : ⁅(u : G), y i⁆ =
                  (⁅(u : G), y i⁆ - sec ⁅u, bQ i⁆) + sec ⁅u, bQ i⁆ := (sub_add_cancel _ _).symm
              rw [hsplit, add_lie]
              exact Ssub.add_mem (Submodule.mem_sup_left (X.lie_mem (x := ⟨_, hdiff_H⟩) hw))
                (hsec_mem ⁅u, bQ i⁆ w hw)
            · have hy_sec : y i = sec (bQ i) := by simp [sec]
              rw [hy_sec]
              exact hsec_mem (bQ i) ⁅(u : G), w⁆ (X.lie_mem hw)
          exact hiSup hm₂ }
    refine ⟨Y, ?_, hfinS⟩
    change ⁅x, v⁆ ∈ Ssub
    have hqx : q ∈ Q := LieSubmodule.subset_lieSpan (Set.mem_singleton q)
    have hx_H : x - sec ⟨q, hqx⟩ ∈ H := by
      rw [← H.mem_toLieSubmodule, ← LieSubmodule.Quotient.mk_eq_zero]
      change π (x - sec ⟨q, hqx⟩) = 0
      rw [map_sub, hπ_sec ⟨q, hqx⟩]; exact sub_self q
    rw [show x = (x - sec ⟨q, hqx⟩) + sec ⟨q, hqx⟩ from (sub_add_cancel _ _).symm, add_lie]
    exact Ssub.add_mem (Submodule.mem_sup_left (X.lie_mem (x := ⟨_, hx_H⟩) hvX))
      (hsec_mem ⟨q, hqx⟩ v hvX)

theorem LieSubalgebra.locallyFiniteSubmodule_def {K G V : Type*} [Field K]
    [LieRing G] [LieAlgebra K G] (H : LieSubalgebra K G)
    (hGH : LieModule.IsLocallyFinite K H (G ⧸ H.toLieSubmodule))
    [AddCommGroup V] [Module K V] [LieRingModule G V] [LieModule K G V] (v : V) :
    v ∈ H.locallyFiniteSubmodule hGH ↔
      ∃ X : LieSubmodule K H V, v ∈ X ∧ Module.Finite K X := Iff.rfl

/-- **Quotient local-finiteness propagation**: if `G ⧸ H.toLieSubmodule` is `H`-locally
finite and an irreducible `G`-module `V` contains a nonzero finite-dimensional `H`-submodule `X`,
then `V` is `H`-locally finite. -/
theorem LieModule.isLocallyFinite_of_exists_finite_submodule {K G V : Type*} [Field K]
    [LieRing G] [LieAlgebra K G] {H : LieSubalgebra K G}
    (hGH : LieModule.IsLocallyFinite K H (G ⧸ H.toLieSubmodule))
    [AddCommGroup V] [Module K V] [LieRingModule G V] [LieModule K G V]
    [LieModule.IsIrreducible K G V] (X : LieSubmodule K H V) [Nontrivial X] [Module.Finite K X] :
    LieModule.IsLocallyFinite K H V := by
  rw [LieModule.isLocallyFinite_iff_exists_finite_submodule]
  have hne : H.locallyFiniteSubmodule (V := V) hGH ≠ ⊥ := by
    obtain ⟨⟨x, hxX⟩, hx0⟩ := exists_ne (0 : X)
    intro hbot
    have hmem : x ∈ H.locallyFiniteSubmodule hGH :=
      (H.locallyFiniteSubmodule_def hGH x).mpr ⟨X, hxX, inferInstance⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hx0 (Subtype.ext hmem)
  have htop : H.locallyFiniteSubmodule (V := V) hGH = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (H.locallyFiniteSubmodule hGH)).resolve_left hne
  exact fun v ↦ (H.locallyFiniteSubmodule_def hGH v).mp (htop ▸ LieSubmodule.mem_top v)

end QuotientPropagation

section VirasoroWhittakerSetup

namespace VirasoroAlgebra

variable {K : Type*} [Field K] [CharZero K]

private lemma toFinsupp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → VirasoroAlgebra K)
    (idx : Option ℤ) :
    (∑ a ∈ s, f a).toFinsupp idx = ∑ a ∈ s, (f a).toFinsupp idx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add,
      Finsupp.add_apply, ih]

private lemma toFinsupp_eq_zero_of_mem_span_Icc {a b : ℤ} {v : VirasoroAlgebra K}
    (hv : v ∈ Submodule.span K (gen K '' (Finset.Icc a b : Set ℤ))) {idx : Option ℤ}
    (hnot : idx ∉ (some '' (Finset.Icc a b : Set ℤ))) : v.toFinsupp idx = 0 := by
  have hsub : Submodule.span K (gen K '' (Finset.Icc a b : Set ℤ)) =
      Submodule.span K (basis K '' (some '' (Finset.Icc a b : Set ℤ))) := by
    rw [← Set.image_comp]; congr 1; ext j; simp
  rw [hsub, Module.Basis.mem_span_image] at hv
  by_contra hne
  rw [← basis_repr_apply] at hne
  exact hnot (hv (Finsupp.mem_support_iff.mpr hne))

/-- Adjoint quotient local finiteness: for any Lie subalgebra `N ≤ posTailSubalgebra K 0`
containing `posTailSubalgebra K k` (`k : ℕ`), `VirasoroAlgebra K ⧸ N.toLieSubmodule` is
`N`-locally finite. -/
theorem isLocallyFinite_quotient_of_posTail_le {k : ℕ} {N : LieSubalgebra K (VirasoroAlgebra K)}
    (hN0 : N ≤ posTailSubalgebra K 0) (hkN : posTailSubalgebra K k ≤ N) :
    _root_.LieModule.IsLocallyFinite K N (VirasoroAlgebra K ⧸ N.toLieSubmodule) := by
  rw [_root_.LieModule.isLocallyFinite_iff_exists_finite_submodule]
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    classical
    let π := LieSubmodule.Quotient.mk' N.toLieSubmodule
    let suppZ : Finset ℤ := insert (0 : ℤ) (x.toFinsupp.support.biUnion fun idx ↦
      match idx with | none => ∅ | some i => {i})
    let M : ℤ := suppZ.min' (Finset.insert_nonempty (0 : ℤ) _)
    let finSet : Finset (VirasoroAlgebra K) :=
      insert (central K) ((Finset.Icc M (k : ℤ)).image (gen K))
    let Ssub : Submodule K (VirasoroAlgebra K ⧸ N.toLieSubmodule) :=
      Submodule.span K (π '' (finSet : Set (VirasoroAlgebra K)))
    have hfinS : Module.Finite K Ssub :=
      Module.Finite.span_of_finite K ((Finset.finite_toSet finSet).image π)
    have hmem_of_ge : ∀ y : VirasoroAlgebra K,
        (∀ j : ℤ, j < M → y.toFinsupp (some j) = 0) → π y ∈ Ssub := by
      intro y hy
      have hy_decomp : y = y.toFinsupp none • central K +
          ∑ idx ∈ y.toFinsupp.support.erase none, y.toFinsupp idx • basis K idx := by
        ext idx
        rw [toFinsupp_add, Finsupp.add_apply, toFinsupp_finset_sum]
        cases idx with
        | none =>
          rw [toFinsupp_smul, toFinsupp_central, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one, Finset.sum_eq_zero (fun a ha ↦ ?_), add_zero]
          rw [toFinsupp_smul, toFinsupp_basis, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase ha).symm, smul_zero]
        | some i =>
          rw [toFinsupp_smul, toFinsupp_central, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne (Option.some_ne_none i), smul_zero, zero_add]
          by_cases hi : some i ∈ y.toFinsupp.support.erase none
          · rw [Finset.sum_eq_single (some i)]
            · simp
            · intro a _ hai; simp [toFinsupp_basis, Finsupp.single_eq_of_ne hai.symm]
            · exact fun h ↦ absurd hi h
          · rw [Finset.sum_eq_zero fun a ha ↦ ?_]
            · rw [Finset.mem_erase] at hi
              exact Finsupp.notMem_support_iff.mp fun h ↦ hi ⟨Option.some_ne_none i, h⟩
            · have hai : some i ≠ a := fun h ↦ hi (h ▸ ha)
              simp [toFinsupp_basis, Finsupp.single_eq_of_ne hai]
      rw [hy_decomp, map_add, map_smul, map_sum]
      refine Ssub.add_mem (Ssub.smul_mem _ (Submodule.subset_span
        ⟨central K, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩)) ?_
      refine Ssub.sum_mem fun idx hidx ↦ ?_
      cases idx with
      | none => exact absurd rfl (Finset.ne_of_mem_erase hidx)
      | some j =>
        rw [basis_some, map_smul]
        by_cases hjM : j < M
        · rw [hy j hjM, zero_smul]; exact Ssub.zero_mem
        · by_cases hjk : j ≤ (k : ℤ)
          · refine Ssub.smul_mem _ (Submodule.subset_span ⟨gen K j, ?_, rfl⟩)
            rw [Finset.mem_coe, Finset.mem_insert]
            exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjk⟩, rfl⟩)
          · have hπ0 : π (gen K j) = 0 := by
              rw [LieSubmodule.Quotient.mk_eq_zero, N.mem_toLieSubmodule]
              exact hkN (gen_mem_posTailSubalgebra K (by omega))
            rw [hπ0, smul_zero]; exact Ssub.zero_mem
    let X : LieSubmodule K N (VirasoroAlgebra K ⧸ N.toLieSubmodule) :=
      { __ := Ssub
        lie_mem := by
          intro u z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨w, hw, rfl⟩
            change ⁅u, π w⁆ ∈ Ssub
            rw [← π.map_lie]
            apply hmem_of_ge
            intro j hjM
            have hu0 : (u : VirasoroAlgebra K) ∈
                Submodule.span K (basis K '' {idx | ∃ p > ((0 : ℕ) : ℤ), idx = some p}) := by
              rw [← posTailSubalgebra_def]; exact hN0 u.2
            suffices ∀ v ∈ Submodule.span K
                (basis K '' {idx | ∃ p > ((0 : ℕ) : ℤ), idx = some p}),
                (⁅v, w⁆).toFinsupp (some j) = 0 from this u.1 hu0
            intro v hv
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
              rw [basis_some]
              rw [Finset.mem_coe, Finset.mem_insert] at hw
              rcases hw with rfl | hw'
              · simp
              · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hw'
                rw [Finset.mem_Icc] at hq₀
                rw [lie_gen_gen, toFinsupp_add, toFinsupp_smul, Finsupp.add_apply,
                  Finsupp.smul_apply, toFinsupp_gen]
                have hne1 : some j ≠ some (p + q₀) := fun h ↦ by have := Option.some.inj h; omega
                rw [Finsupp.single_eq_of_ne hne1, smul_zero, zero_add]
                split_ifs with hpq
                · rw [toFinsupp_smul, toFinsupp_central, Finsupp.smul_apply,
                    Finsupp.single_eq_of_ne (Option.some_ne_none j), smul_zero]
                · rfl
            · simp
            · intro a b _ _ ha hb
              rw [add_lie, toFinsupp_add, Finsupp.add_apply, ha, hb, add_zero]
            · intro r a _ ha
              rw [smul_lie, toFinsupp_smul, Finsupp.smul_apply, ha, smul_zero]
          · rw [lie_zero]; exact Ssub.zero_mem
          · intro a b _ _ ha hb; rw [lie_add]; exact Ssub.add_mem ha hb
          · intro r a _ ha; rw [lie_smul]; exact Ssub.smul_mem r ha }
    refine ⟨X, hmem_of_ge x fun j hjM ↦ ?_, hfinS⟩
    by_contra hne
    refine not_le_of_gt hjM (Finset.min'_le suppZ j ?_)
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨some j, Finsupp.mem_support_iff.mpr hne,
        Finset.mem_singleton_self j⟩)

/-- **Quotient local-finiteness lemma for `𝔙_+^{(k)}`**: if an irreducible
`VirasoroAlgebra K`-module `V` contains a nonzero finite-dimensional `posTailSubalgebra K k`-
submodule `X`, then `V` is a locally finite `posTailSubalgebra K k`-module. -/
theorem isLocallyFinite_posTail_of_exists_finite_submodule {k : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [LieRingModule (VirasoroAlgebra K) V]
    [LieModule K (VirasoroAlgebra K) V] [LieModule.IsIrreducible K (VirasoroAlgebra K) V]
    (X : LieSubmodule K (posTailSubalgebra K k) V) [Nontrivial X] [Module.Finite K X] :
    _root_.LieModule.IsLocallyFinite K (posTailSubalgebra K k) V :=
  _root_.LieModule.isLocallyFinite_of_exists_finite_submodule
    (isLocallyFinite_quotient_of_posTail_le (posTailSubalgebra_antitone K (Nat.zero_le k)) le_rfl)
    X

private lemma posTail_two_mul_add_one_le_ideal_of_gen_mem {k : ℕ}
    {N : LieSubalgebra K (VirasoroAlgebra K)} (hkN : posTailSubalgebra K k ≤ N)
    (I : LieIdeal K N) {s : ℕ} (hks : k < s)
    (hsI : (⟨gen K (s : ℤ), hkN (gen_mem_posTailSubalgebra K (Nat.cast_lt.mpr hks))⟩ : N) ∈ I) :
    ∀ (x : VirasoroAlgebra K) (hx : x ∈ posTailSubalgebra K (2 * s + 1)),
      (⟨x, hkN (posTailSubalgebra_antitone K (by omega) hx)⟩ : N) ∈ I := by
  intro x hx
  have hx_span :
      x ∈ Submodule.span K (basis K '' {idx | ∃ i > ((2 * s + 1 : ℕ) : ℤ), idx = some i}) := by
    rwa [← posTailSubalgebra_def]
  suffices hsub : ∀ y : VirasoroAlgebra K,
      y ∈ Submodule.span K (basis K '' {idx | ∃ i > ((2 * s + 1 : ℕ) : ℤ), idx = some i}) →
      ∃ yN : N, yN.1 = y ∧ yN ∈ I by
    obtain ⟨yN, hyN, hyNI⟩ := hsub x hx_span
    rwa [show (⟨x, hkN (posTailSubalgebra_antitone K (by omega) hx)⟩ : N) = yN from
      Subtype.ext hyN.symm]
  intro y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [basis_some]
    have his : (k : ℤ) < i - s := by push_cast at hi; omega
    let u : N := ⟨gen K (i - s), hkN (gen_mem_posTailSubalgebra K his)⟩
    let v : N := ⟨gen K s, hkN (gen_mem_posTailSubalgebra K (Nat.cast_lt.mpr hks))⟩
    have hcoef : (((s : ℤ) - (i - s) : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (by push_cast at hi; omega)
    refine ⟨(((s : ℤ) - (i - s) : ℤ) : K)⁻¹ • ⁅u, v⁆, ?_, I.smul_mem _ (I.lie_mem hsI)⟩
    change (((s : ℤ) - (i - s) : ℤ) : K)⁻¹ • ⁅gen K (i - s), gen K s⁆ = gen K i
    rw [lie_gen_gen_of_add_ne_zero (by push_cast at hi; omega), show i - s + s = i by omega,
      inv_smul_smul₀ hcoef]
  · exact ⟨0, rfl, I.zero_mem⟩
  · rintro a b - - ⟨ya, rfl, hya⟩ ⟨yb, rfl, hyb⟩; exact ⟨ya + yb, rfl, I.add_mem hya hyb⟩
  · rintro r a - ⟨ya, rfl, hya⟩; exact ⟨r • ya, rfl, I.smul_mem r hya⟩

/-- **Finite-codimension ideals of positive Virasoro subalgebras**: for any Lie subalgebra `N`
containing `posTailSubalgebra K k` (`k : ℕ`), every Lie ideal `I` of `N` of finite codimension
contains `posTailSubalgebra K m` for some `m ≥ k`. -/
theorem exists_posTail_le_of_finite_codim_ideal {k : ℕ}
    {N : LieSubalgebra K (VirasoroAlgebra K)} (hkN : posTailSubalgebra K k ≤ N)
    (I : LieIdeal K N) [Module.Finite K (N ⧸ I.toSubmodule)] :
    ∃ (m : ℕ) (hkm : k ≤ m), ∀ (x : VirasoroAlgebra K) (hx : x ∈ posTailSubalgebra K m),
      (⟨x, hkN (posTailSubalgebra_antitone K hkm hx)⟩ : N) ∈ I := by
  classical
  let d := Module.finrank K (N ⧸ I.toSubmodule)
  let fam : Fin (d + 1) → N := fun j ↦
    ⟨gen K (k + 1 + j.1 : ℕ), hkN (gen_mem_posTailSubalgebra K (by omega))⟩
  have hnot_li : ¬ LinearIndependent K (fun j : Fin (d + 1) ↦ I.mkQ (fam j)) := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; change d + 1 ≤ d at hcard; omega
  obtain ⟨g, hg0, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let y0 : N := ∑ j : Fin (d + 1), g j • fam j
  have hy0_I : y0 ∈ I := by rw [← LieIdeal.mkQ_eq_zero, map_sum]; simpa [y0, map_smul] using hg0
  have hy0_ne : y0.1 ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : VirasoroAlgebra K ↦ v.toFinsupp (some (k + 1 + j₀.1 : ℕ))) h0
    have hcoey0 : y0.1 = ∑ j : Fin (d + 1), g j • (fam j).1 := by simp [y0]
    rw [hcoey0, toFinsupp_finset_sum, toFinsupp_zero, Finsupp.zero_apply,
      Finset.sum_eq_single j₀] at hcoord
    · simp only [fam, toFinsupp_smul, toFinsupp_gen, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hcoord
      exact hj₀ hcoord
    · intro j _ hjj₀
      have hne : some ((k + 1 + j₀.1 : ℕ) : ℤ) ≠ some ((k + 1 + j.1 : ℕ) : ℤ) := by
        intro h; apply hjj₀; apply Fin.ext; have := Option.some.inj h; omega
      dsimp only [fam]
      rw [toFinsupp_smul, toFinsupp_gen, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne,
        smul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j₀) hj
  have hex_width : ∃ w : ℕ, ∃ s : ℕ, k < s ∧ ∃ y : N, y ∈ I ∧ y.1 ≠ 0 ∧
      y.1 ∈ Submodule.span K (gen K '' (Finset.Icc (s : ℤ) (s + w : ℤ) : Set ℤ)) := by
    refine ⟨d, k + 1, by omega, y0, hy0_I, hy0_ne, ?_⟩
    have hcoey0 : y0.1 = ∑ j : Fin (d + 1), g j • gen K (k + 1 + j.1 : ℕ) := by simp [y0, fam]
    rw [hcoey0]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (g j) (Submodule.subset_span ?_)
    exact ⟨(k + 1 + j.1 : ℕ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
  have hex_single : ∃ (s : ℕ) (hs : k < s),
      (⟨gen K s, hkN (gen_mem_posTailSubalgebra K (Nat.cast_lt.mpr hs))⟩ : N) ∈ I := by
    obtain ⟨w, hw⟩ := hex_width
    induction w using Nat.strongRecOn with
    | ind w ih =>
      obtain ⟨s, hs, y, hyI, hy_ne, hy_span⟩ := hw
      let suppY : Finset ℤ := (Finset.Icc (s : ℤ) (s + w : ℤ)).filter
        fun j ↦ y.1.toFinsupp (some j) ≠ 0
      have hsupp_nonempty : suppY.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hy_ne (VirasoroAlgebra.ext ?_)
        ext (_ | j)
        · exact toFinsupp_eq_zero_of_mem_span_Icc hy_span (by simp)
        · by_cases hj : j ∈ Finset.Icc (s : ℤ) (s + w : ℤ)
          · exact not_not.mp fun hne ↦
              Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨hj, hne⟩)
          · exact toFinsupp_eq_zero_of_mem_span_Icc hy_span (by simpa using hj)
      let jmin : ℤ := suppY.min' hsupp_nonempty
      let jmax : ℤ := suppY.max' hsupp_nonempty
      have hjmin_mem : jmin ∈ suppY := Finset.min'_mem suppY hsupp_nonempty
      have hjmax_mem : jmax ∈ suppY := Finset.max'_mem suppY hsupp_nonempty
      have hjmin_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hjmin_mem).1
      have hjmax_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hjmax_mem).1
      have hy_decomp : y.1 = ∑ j ∈ Finset.Icc jmin jmax, y.1.toFinsupp (some j) • gen K j := by
        ext idx
        rw [toFinsupp_finset_sum]
        cases idx with
        | none =>
          rw [toFinsupp_eq_zero_of_mem_span_Icc hy_span (by simp), Finset.sum_eq_zero]
          intro j _; simp [Finsupp.single_eq_of_ne (Option.some_ne_none j).symm]
        | some r =>
          by_cases hr : r ∈ Finset.Icc jmin jmax
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hjr
              have hne : some r ≠ some j := fun h ↦ hjr (Option.some.inj h).symm
              simp [Finsupp.single_eq_of_ne hne]
            · exact fun hnot ↦ absurd hr hnot
          · rw [Finset.sum_eq_zero]
            · by_cases hrs : r ∈ Finset.Icc (s : ℤ) (s + w : ℤ)
              · by_contra hne
                have hr_supp : r ∈ suppY := Finset.mem_filter.mpr ⟨hrs, hne⟩
                exact hr (Finset.mem_Icc.mpr ⟨Finset.min'_le suppY r hr_supp,
                  Finset.le_max' suppY r hr_supp⟩)
              · exact toFinsupp_eq_zero_of_mem_span_Icc hy_span (by simpa using hrs)
            · intro j hj
              have hjr : some r ≠ some j := fun h ↦ hr ((Option.some.inj h) ▸ hj)
              simp [Finsupp.single_eq_of_ne hjr]
      by_cases heq : jmin = jmax
      · let m₀ : ℕ := jmin.toNat
        have hm₀ : (m₀ : ℤ) = jmin := Int.toNat_of_nonneg (by omega)
        have hkmin : k < m₀ := by omega
        have hsing : Finset.Icc jmin jmax = {jmin} := by rw [← heq]; exact Finset.Icc_self _
        rw [hsing, Finset.sum_singleton] at hy_decomp
        let c₀ : K := y.1.toFinsupp (some jmin)
        have hc0 : c₀ ≠ 0 := (Finset.mem_filter.mp hjmin_mem).2
        have hy_c₀ : y.1 = c₀ • gen K jmin := hy_decomp
        refine ⟨m₀, hkmin, ?_⟩
        suffices (⟨gen K m₀, _⟩ : N) = c₀⁻¹ • y from this ▸ I.smul_mem c₀⁻¹ hyI
        apply Subtype.ext
        change gen K (m₀ : ℤ) = c₀⁻¹ • y.1
        rw [hm₀, hy_c₀, inv_smul_smul₀ hc0]
      · have hlt : jmin < jmax := lt_of_le_of_ne (Finset.min'_le suppY jmax hjmax_mem) heq
        let u : N := ⟨gen K jmin, hkN (gen_mem_posTailSubalgebra K (by omega))⟩
        let z : N := ⁅u, y⁆
        have hzI : z ∈ I := I.lie_mem hyI
        have hz_coe : z.1 = ∑ j ∈ Finset.Icc (jmin + 1) jmax,
            (y.1.toFinsupp (some j) * ((j - jmin : ℤ) : K)) • gen K (jmin + j) := by
          change ⁅gen K jmin, y.1⁆ = _
          conv_lhs => rw [hy_decomp]
          rw [lie_sum]
          have hsplit : Finset.Icc jmin jmax = insert jmin (Finset.Icc (jmin + 1) jmax) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), lie_smul, lie_self, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [lie_smul, lie_gen_gen_of_add_ne_zero (by omega), smul_smul]
        have hz_ne : z.1 ≠ 0 := by
          intro hz0
          have hcoord :=
            congrArg (fun v : VirasoroAlgebra K ↦ v.toFinsupp (some (jmin + jmax))) hz0
          rw [hz_coe, toFinsupp_finset_sum, toFinsupp_zero, Finsupp.zero_apply,
            Finset.sum_eq_single jmax] at hcoord
          · simp only [toFinsupp_smul, toFinsupp_gen, Finsupp.smul_apply,
              Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
            exact mul_ne_zero (Finset.mem_filter.mp hjmax_mem).2
              (Int.cast_ne_zero.mpr (by omega)) hcoord
          · intro j _ hjj
            have hne : some (jmin + jmax) ≠ some (jmin + j) := by
              intro h; apply hjj; have h' := Option.some.inj h; omega
            simp [Finsupp.single_eq_of_ne hne]
          · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
        let w' : ℕ := (jmax - (jmin + 1)).toNat
        have hw' : w' < w := by omega
        let s' : ℕ := (2 * jmin + 1).toNat
        have hs' : k < s' := by omega
        refine ih w' hw' ⟨s', hs', z, hzI, hz_ne, ?_⟩
        rw [hz_coe]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Finset.mem_Icc] at hj
        exact ⟨jmin + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
  obtain ⟨s, hks, hsI⟩ := hex_single
  exact ⟨2 * s + 1, by omega, posTail_two_mul_add_one_le_ideal_of_gen_mem hkN I hks hsI⟩

/-- Lower central series upper bound for `N ≤ posTailSubalgebra K 0`: every `x ∈ N_i` belongs to
`posTailSubalgebra K i`. -/
theorem lowerCentralSeries_le_posTail {N : LieSubalgebra K (VirasoroAlgebra K)}
    (hN0 : N ≤ posTailSubalgebra K 0) (i : ℕ) :
    ∀ x : N, x ∈ LieModule.lowerCentralSeries K N N i →
      (x : VirasoroAlgebra K) ∈ posTailSubalgebra K i := by
  induction i with
  | zero => exact fun x _ ↦ hN0 x.2
  | succ i ih =>
    intro x hx
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, -, v, hv, rfl⟩
      have hu : u.1 ∈ Submodule.span K (basis K '' {idx | ∃ p > ((0 : ℕ) : ℤ), idx = some p}) := by
        rw [← posTailSubalgebra_def]; exact hN0 u.2
      have hv' : v.1 ∈ Submodule.span K (basis K '' {idx | ∃ q > (i : ℤ), idx = some q}) := by
        rw [← posTailSubalgebra_def]; exact ih v hv
      change ⁅u.1, v.1⁆ ∈ posTailSubalgebra K (i + 1)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
        · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          rw [basis_some, basis_some, lie_gen_gen_of_add_ne_zero (by push_cast at hp; omega)]
          exact (posTailSubalgebra K (i + 1)).smul_mem _
            (gen_mem_posTailSubalgebra K (by push_cast at hp ⊢; omega))
        · rw [lie_zero]; exact (posTailSubalgebra K (i + 1)).zero_mem
        · intro a b _ _ ha hb; rw [lie_add]; exact (posTailSubalgebra K (i + 1)).add_mem ha hb
        · intro r a _ ha; rw [lie_smul]; exact (posTailSubalgebra K (i + 1)).smul_mem r ha
      · rw [zero_lie]; exact (posTailSubalgebra K (i + 1)).zero_mem
      · intro a b _ _ ha hb; rw [add_lie]; exact (posTailSubalgebra K (i + 1)).add_mem ha hb
      · intro r a _ ha; rw [smul_lie]; exact (posTailSubalgebra K (i + 1)).smul_mem r ha
    · exact (posTailSubalgebra K (i + 1)).zero_mem
    · intro a b _ _ ha hb; exact (posTailSubalgebra K (i + 1)).add_mem ha hb
    · intro r a _ ha; exact (posTailSubalgebra K (i + 1)).smul_mem r ha

/-- Lower central series lower bound for `posTailSubalgebra K k ≤ N`: for every `i : ℕ`, there is
`B : ℕ` such that `posTailSubalgebra K B` lies in `N_i`. -/
theorem exists_posTail_le_lowerCentralSeries {k : ℕ} {N : LieSubalgebra K (VirasoroAlgebra K)}
    (hkN : posTailSubalgebra K k ≤ N) (i : ℕ) :
    ∃ (B : ℕ) (hkB : k ≤ B), ∀ (x : VirasoroAlgebra K) (hx : x ∈ posTailSubalgebra K B),
      (⟨x, hkN (posTailSubalgebra_antitone K hkB hx)⟩ : N) ∈
        LieModule.lowerCentralSeries K N N i := by
  induction i with
  | zero => exact ⟨k, le_rfl, fun _ _ ↦ LieSubmodule.mem_top _⟩
  | succ i ih =>
    obtain ⟨B, hkB, hB⟩ := ih
    refine ⟨2 * B + 3, by omega, fun x hx ↦ ?_⟩
    have hx_span :
        x ∈ Submodule.span K (basis K '' {idx | ∃ j > ((2 * B + 3 : ℕ) : ℤ), idx = some j}) := by
      rwa [← posTailSubalgebra_def]
    suffices hsub : ∀ y : VirasoroAlgebra K,
        y ∈ Submodule.span K (basis K '' {idx | ∃ j > ((2 * B + 3 : ℕ) : ℤ), idx = some j}) →
        ∃ yN : N, yN.1 = y ∧ yN ∈ LieModule.lowerCentralSeries K N N (i + 1) by
      obtain ⟨yN, hyN, hyN_mem⟩ := hsub x hx_span
      rwa [show (⟨x, hkN (posTailSubalgebra_antitone K (by omega) hx)⟩ : N) = yN from
        Subtype.ext hyN.symm]
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [basis_some]
      have hj' : 2 * (B : ℤ) + 3 < j := by push_cast at hj; omega
      have h1 : gen K (B + 1 : ℕ) ∈ posTailSubalgebra K B :=
        gen_mem_posTailSubalgebra K (by omega)
      have h2 : gen K (j - (B + 1)) ∈ posTailSubalgebra K B :=
        gen_mem_posTailSubalgebra K (by omega)
      let u : N := ⟨gen K (B + 1 : ℕ), hkN (posTailSubalgebra_antitone K hkB h1)⟩
      let v : N := ⟨gen K (j - (B + 1)), hkN (posTailSubalgebra_antitone K hkB h2)⟩
      have hbr_lcs : ⁅u, v⁆ ∈ LieModule.lowerCentralSeries K N N (i + 1) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (hB _ h2)
      have hcoef : (((j - (B + 1)) - ((B : ℤ) + 1) : ℤ) : K) ≠ 0 :=
        Int.cast_ne_zero.mpr (by omega)
      refine ⟨(((j - (B + 1)) - ((B : ℤ) + 1) : ℤ) : K)⁻¹ • ⁅u, v⁆, ?_,
        (LieModule.lowerCentralSeries K N N (i + 1)).smul_mem _ hbr_lcs⟩
      change (((j - (B + 1)) - ((B : ℤ) + 1) : ℤ) : K)⁻¹ •
        ⁅gen K ((B : ℤ) + 1), gen K (j - (B + 1))⁆ = gen K j
      rw [lie_gen_gen_of_add_ne_zero (by omega), show (B : ℤ) + 1 + (j - (B + 1)) = j by omega,
        inv_smul_smul₀ hcoef]
    · exact ⟨0, rfl, (LieModule.lowerCentralSeries K N N (i + 1)).zero_mem⟩
    · rintro a b - - ⟨ya, rfl, hya⟩ ⟨yb, rfl, hyb⟩
      exact ⟨ya + yb, rfl, (LieModule.lowerCentralSeries K N N (i + 1)).add_mem hya hyb⟩
    · rintro r a - ⟨ya, rfl, hya⟩
      exact ⟨r • ya, rfl, (LieModule.lowerCentralSeries K N N (i + 1)).smul_mem r hya⟩

/-- **Equality of categories `𝔉_𝔫 = 𝔚_𝔫` for Virasoro positive subalgebras**: for any Lie
subalgebra `N ≤ posTailSubalgebra K 0` containing `posTailSubalgebra K k` (`k : ℕ`), an `N`-module
`V` belongs to `InWhittakerCat K N V` if and only if `V` is finite-dimensional over `K`. -/
theorem inWhittakerCat_iff_finite {k : ℕ} {N : LieSubalgebra K (VirasoroAlgebra K)}
    (hN0 : N ≤ posTailSubalgebra K 0) (hkN : posTailSubalgebra K k ≤ N)
    (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule N V] [LieModule K N V] :
    _root_.LieModule.InWhittakerCat K N V ↔ Module.Finite K V := by
  rw [_root_.LieModule.inWhittakerCat_def]
  refine ⟨fun h ↦ h.1, fun hfin ↦ ⟨hfin, ?_⟩⟩
  let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K V) := LieAlgebra.ofAssociativeAlgebra
  let ρ := LieModule.toEnd K N V
  let I : LieIdeal K N := ρ.ker
  have _ : Module.Finite K (Module.End K V) := inferInstance
  let quotToEnd : (N ⧸ I.toSubmodule) →ₗ[K] Module.End K V :=
    Submodule.liftQ I.toSubmodule ρ.toLinearMap le_rfl
  have hquot_inj : Function.Injective quotToEnd := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot I.toSubmodule ρ.toLinearMap le_rfl le_rfl
  have _ : Module.Finite K (N ⧸ I.toSubmodule) := Module.Finite.of_injective quotToEnd hquot_inj
  obtain ⟨m, _, hmI⟩ := exists_posTail_le_of_finite_codim_ideal hkN I
  refine ⟨m + 1, by omega, fun x hx v ↦ ?_⟩
  have hx_pos : x.1 ∈ posTailSubalgebra K m :=
    posTailSubalgebra_antitone K (by omega : m ≤ m + 1)
      (lowerCentralSeries_le_posTail hN0 (m + 1) x hx)
  have hxI : x ∈ I := by convert hmI x.1 hx_pos
  have hρ0 : ρ x = 0 := hxI
  exact LinearMap.congr_fun hρ0 v

/-- **Whittaker pair theorem for Virasoro positive subalgebras**: for any Lie subalgebra
`N ≤ posTailSubalgebra K 0` containing `posTailSubalgebra K k` (`k : ℕ`), `(VirasoroAlgebra K, N)`
is a Whittaker pair (`N.IsWhittakerPair`). -/
theorem isWhittakerPair_of_posTail_le {k : ℕ} {N : LieSubalgebra K (VirasoroAlgebra K)}
    (hN0 : N ≤ posTailSubalgebra K 0) (hkN : posTailSubalgebra K k ≤ N) :
    N.IsWhittakerPair := by
  rw [LieSubalgebra.isWhittakerPair_def, LieAlgebra.isQuasiNilpotent_def]
  refine ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_iInf] at hx
    have hx_zero : x.1 = 0 := by
      ext idx
      have hx0 := (mem_posTailSubalgebra_iff K).mp (hN0 x.2)
      cases idx with
      | none => exact hx0.1
      | some j =>
        by_cases hj0 : j ≤ 0
        · exact hx0.2 j hj0
        · lift j to ℕ using (by omega)
          exact ((mem_posTailSubalgebra_iff K).mp
            (lowerCentralSeries_le_posTail hN0 j x (hx j))).2 j le_rfl
    rw [show x = 0 from Subtype.ext hx_zero]
    exact LieSubmodule.zero_mem _
  · obtain ⟨B, _, hB⟩ := exists_posTail_le_lowerCentralSeries hkN i
    let Ksub : Submodule K N :=
      (posTailSubalgebra K B).toSubmodule.comap N.toSubmodule.subtype
    let toTrunc : N →ₗ[K] TruncatedPosVirasoro K B :=
      (TruncatedPosVirasoro.mkQ K B).toLinearMap.comp
        (Submodule.inclusion (hN0.trans (posTailSubalgebra_le_nonneg K 0)))
    have hker_eq : LinearMap.ker toTrunc = Ksub := by
      ext u
      rw [LinearMap.mem_ker]
      change TruncatedPosVirasoro.mkQ K B
          ⟨u.1, (hN0.trans (posTailSubalgebra_le_nonneg K 0)) u.2⟩ = 0 ↔
        u.1 ∈ posTailSubalgebra K B
      rw [TruncatedPosVirasoro.mkQ_def, LieIdeal.mkQ_eq_zero, posTailIdeal_def]
    let emb : (N ⧸ Ksub) →ₗ[K] TruncatedPosVirasoro K B :=
      Submodule.liftQ Ksub toTrunc hker_eq.symm.le
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot Ksub toTrunc hker_eq.symm.le hker_eq.le
    have _ : Module.Finite K (N ⧸ Ksub) := Module.Finite.of_injective emb hemb_inj
    have hle_lcs : Ksub ≤ (LieModule.lowerCentralSeries K N N i).toSubmodule := by
      intro u hu
      have huB : u.1 ∈ posTailSubalgebra K B := hu
      convert hB u.1 huB
    exact Module.Finite.of_surjective (Submodule.factor hle_lcs)
      (Submodule.factor_surjective hle_lcs)
  · rw [_root_.LieModule.isLocallyInWhittakerCat_def]
    intro q
    obtain ⟨X, hqX, hfinX⟩ :=
      (_root_.LieModule.isLocallyFinite_iff_exists_finite_submodule.mp
        (isLocallyFinite_quotient_of_posTail_le hN0 hkN)) q
    exact ⟨X, hqX, (inWhittakerCat_iff_finite hN0 hkN X).mpr hfinX⟩

end VirasoroAlgebra

end VirasoroWhittakerSetup
