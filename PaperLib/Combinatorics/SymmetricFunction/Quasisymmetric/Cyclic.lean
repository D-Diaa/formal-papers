module

public import PaperLib.Combinatorics.SymmetricFunction.Quasisymmetric.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Logic.Equiv.Fintype

/-!
# Cyclic Quasisymmetric Formal Power Series and Orbit-Sum Basis

This module develops the subalgebra $\mathrm{cQSym}(R) \subseteq \mathrm{QSym}(R)$ of cyclically
quasisymmetric formal power series over a commutative semiring $R$, its homogeneous submodules
$\mathrm{cQSym}_n(R)$, the strict inclusions $\mathrm{Sym}(R) \subsetneq \mathrm{cQSym}(R)
\subsetneq \mathrm{QSym}(R)$, the monomial and fundamental cyclic quasisymmetric functions
$M^{\mathrm{cyc}}_\alpha$, $M^{\mathrm{cyc}}_{n, E}$, $F^{\mathrm{cyc}}_{n, E}$, and
$\widetilde{M}^{\mathrm{cyc}}_C$, the Adin--Gessel--Reiner--Roichman expansion formulas,
inclusion--exclusion, and the orbit-sum free $R$-module basis of $\mathrm{cQSym}_n(R)$.

## Main declarations

- **Cyclic quasisymmetric & symmetric series**: `PaperLib.MvPowerSeries.IsCyclicQuasisymmetric`,
  `PaperLib.MvPowerSeries.isCyclicQuasisymmetric_iff_rotate`,
  `PaperLib.MvPowerSeries.IsCyclicQuasisymmetric.mul`, `PaperLib.MvPowerSeries.IsSymmetricSeries`,
  `PaperLib.MvPowerSeries.isSymmetricSeries_iff_rename`,
  `PaperLib.MvPowerSeries.IsSymmetricSeries.isCyclicQuasisymmetric`.
- **Algebras and graded submodules**: `PaperLib.Quasisymmetric.cQSym`,
  `PaperLib.Quasisymmetric.cQSymHomogeneous`, `PaperLib.Quasisymmetric.Sym`,
  `PaperLib.Quasisymmetric.SymHomogeneous`, `PaperLib.Quasisymmetric.Sym_le_cQSym`,
  `PaperLib.Quasisymmetric.cQSym_le_QSym`, `PaperLib.Quasisymmetric.Sym_lt_cQSym`,
  `PaperLib.Quasisymmetric.cQSym_lt_QSym`.
- **Monomial & fundamental cyclic functions**: `PaperLib.Quasisymmetric.cyclicMonomialQSym`,
  `PaperLib.Quasisymmetric.cyclicMonomialSubsetQSym`,
  `PaperLib.Quasisymmetric.cyclicFundamentalQSym`,
  `PaperLib.Quasisymmetric.cyclicOrbitMonomialQSym`,
  `PaperLib.Quasisymmetric.toQSym_cyclicMonomialSubsetQSym`,
  `PaperLib.Quasisymmetric.toQSym_cyclicFundamentalQSym`,
  `PaperLib.Quasisymmetric.cyclicMonomialSubsetQSym_eq_sum_cyclicFundamentalQSym`,
  `PaperLib.Quasisymmetric.sum_cyclicFundamentalQSym_alternating_eq_zero`.
- **Orbit-sum basis**: `PaperLib.Quasisymmetric.cyclicOrbitMonomialBasis`.
-/

public section

noncomputable section

namespace PaperLib

/-! ### 1. Cyclically Quasisymmetric and Symmetric Formal Power Series -/

namespace MvPowerSeries

open _root_.MvPowerSeries

section CyclicQuasisymmetricSeries
variable {R : Type*} [Semiring R]

private theorem finsuppOfComp_orderEmbOfFin (u : ℕ+ →₀ ℕ) :
    let α := Quasisymmetric.compOfFinsupp u
    let hlen : u.support.card = α.length := (Quasisymmetric.length_compOfFinsupp u).symm
    Quasisymmetric.finsuppOfComp α (u.support.orderEmbOfFin hlen) = u := by
  intro α hlen; set f := u.support.orderEmbOfFin hlen; ext x
  by_cases hx : x ∈ u.support
  · obtain ⟨k, rfl⟩ : x ∈ Set.range f := by
      rwa [show Set.range f = u.support from Finset.range_orderEmbOfFin _ _]
    rw [Quasisymmetric.finsuppOfComp_apply_self f.strictMono k]
    have hget : (Quasisymmetric.suppVals u)[k.1]? = some (α.blocksFun k) := by
      have hk : k.1 < α.blocks.length := by rw [Composition.blocks_length]; exact k.2
      rw [← Quasisymmetric.blocks_compOfFinsupp u, List.getElem?_eq_getElem hk]; rfl
    rw [Quasisymmetric.suppVals_def, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [u.support.length_sort, hlen]; exact k.2)] at hget
    simpa [f, Finset.orderEmbOfFin_apply] using (Option.some.inj hget).symm
  · rw [Quasisymmetric.finsuppOfComp_apply_of_notMem_range fun ⟨k, hk⟩ ↦
      hx (hk ▸ Finset.orderEmbOfFin_mem u.support hlen k)]
    exact (Finsupp.notMem_support_iff.mp hx).symm

/-- `f : MvPowerSeries ℕ+ R` is cyclically quasisymmetric if `coeff u f = coeff v f` whenever the
positive exponent compositions of `u` and `v` are cyclic rotations of each other. -/
def IsCyclicQuasisymmetric (f : MvPowerSeries ℕ+ R) : Prop :=
  ∀ (u v : ℕ+ →₀ ℕ),
    (Quasisymmetric.compOfFinsupp u).blocks.IsRotated
      (Quasisymmetric.compOfFinsupp v).blocks → coeff u f = coeff v f

/-- Definitional unfolding of `MvPowerSeries.IsCyclicQuasisymmetric`. -/
theorem isCyclicQuasisymmetric_def (f : MvPowerSeries ℕ+ R) :
    IsCyclicQuasisymmetric f =
      (∀ (u v : ℕ+ →₀ ℕ),
        (Quasisymmetric.compOfFinsupp u).blocks.IsRotated
          (Quasisymmetric.compOfFinsupp v).blocks → coeff u f = coeff v f) := by rfl

/-- `f` is cyclically quasisymmetric iff `coeff u f` is invariant under cyclic rotations of
`Quasisymmetric.suppVals u`. -/
theorem isCyclicQuasisymmetric_iff_suppVals {f : MvPowerSeries ℕ+ R} :
    IsCyclicQuasisymmetric f ↔ ∀ (u v : ℕ+ →₀ ℕ),
      (Quasisymmetric.suppVals u).IsRotated (Quasisymmetric.suppVals v) →
        coeff u f = coeff v f := by
  rw [isCyclicQuasisymmetric_def]; simp_rw [Quasisymmetric.blocks_compOfFinsupp]

/-- Equivalence between `IsCyclicQuasisymmetric` and invariance under rotating positive exponent
tuples `a : List ℕ+` across strictly increasing variable index sequences. -/
theorem isCyclicQuasisymmetric_iff_rotate {f : MvPowerSeries ℕ+ R} :
    IsCyclicQuasisymmetric f ↔
      ∀ (a : List ℕ+) (r : ℕ) (i : Fin a.length → ℕ+) (j : Fin (a.rotate r).length → ℕ+),
        StrictMono i → StrictMono j →
          coeff (∑ k, Finsupp.single (i k) (a[k.1] : ℕ)) f =
            coeff (∑ k, Finsupp.single (j k) ((a.rotate r)[k.1] : ℕ)) f := by
  constructor
  · intro hf a r i j hi hj
    have hmk : ∀ (l : List ℕ+) (f : Fin l.length → ℕ+),
        let c : Composition (l.map PNat.val).sum :=
          ⟨l.map PNat.val, fun hx ↦ let ⟨p, _, hp⟩ := List.mem_map.mp hx; hp ▸ p.pos, rfl⟩
        (∑ k : Fin l.length, Finsupp.single (f k) (l[k.1] : ℕ)) =
          Quasisymmetric.finsuppOfComp c (f ∘ (finCongr (List.length_map _).symm).symm) := by
      intro l f c; rw [Quasisymmetric.finsuppOfComp_def,
        ← Equiv.sum_comp (finCongr (List.length_map _).symm)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [c, Composition.blocksFun]
    rw [hmk a i, hmk (a.rotate r) j]; refine hf _ _ ?_
    rw [Quasisymmetric.blocks_compOfFinsupp, Quasisymmetric.blocks_compOfFinsupp,
      Quasisymmetric.suppVals_finsuppOfComp (hi.comp fun _ _ h ↦ h),
      Quasisymmetric.suppVals_finsuppOfComp (hj.comp fun _ _ h ↦ h)]
    change (a.map PNat.val).IsRotated ((a.rotate r).map PNat.val)
    rw [List.map_rotate]; exact ⟨r, rfl⟩
  · intro h u v huv
    rw [Quasisymmetric.blocks_compOfFinsupp, Quasisymmetric.blocks_compOfFinsupp] at huv
    rcases huv with ⟨r, hr⟩
    let α := Quasisymmetric.compOfFinsupp u
    let a : List ℕ+ := List.ofFn fun k : Fin α.length ↦ (α.blocksFun k - 1).succPNat
    have ha_map : a.map PNat.val = Quasisymmetric.suppVals u := by
      have hfα : ∀ k : Fin α.length, (((α.blocksFun k - 1).succPNat : ℕ+) : ℕ) = α.blocksFun k :=
        fun k ↦ by rw [Nat.succPNat_coe]; have := α.one_le_blocksFun k; omega
      dsimp only [a]; rw [List.map_ofFn, show PNat.val ∘ _ = α.blocksFun from funext hfα,
        α.ofFn_blocksFun, Quasisymmetric.blocks_compOfFinsupp u]
    have hsum : ∀ (w : ℕ+ →₀ ℕ) (l : List ℕ+) (hl : w.support.card = l.length),
        l.map PNat.val = Quasisymmetric.suppVals w →
        (∑ k : Fin l.length,
          Finsupp.single (w.support.orderEmbOfFin hl (finCongr rfl k)) (l[k.1] : ℕ)) = w :=
      fun w l hl hmap ↦ by
        let β := Quasisymmetric.compOfFinsupp w
        have hlen : l.length = β.length := by
          rw [← List.length_map PNat.val, hmap, Quasisymmetric.length_suppVals,
            Quasisymmetric.length_compOfFinsupp]
        refine Eq.trans ?_ (finsuppOfComp_orderEmbOfFin w)
        rw [Quasisymmetric.finsuppOfComp_def, ← Equiv.sum_comp (finCongr hlen)]
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (Finsupp.single _) ?_
        have hget := congrArg (fun m : List ℕ ↦ m[k.1]?)
          (hmap.trans (Quasisymmetric.blocks_compOfFinsupp w).symm)
        have hkβ : k.1 < β.blocks.length := by rw [Composition.blocks_length, ← hlen]; exact k.2
        rw [List.getElem?_map, List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem hkβ,
          Option.map_some, Option.some.injEq] at hget
        exact hget
    have ha_len : u.support.card = a.length := by
      rw [← Quasisymmetric.length_suppVals u, ← ha_map, List.length_map]
    have har_len : v.support.card = (a.rotate r).length := by
      rw [← Quasisymmetric.length_suppVals v, ← hr, List.length_rotate,
        Quasisymmetric.length_suppVals u, ha_len, List.length_rotate]
    rw [← hsum u a ha_len ha_map,
      ← hsum v (a.rotate r) har_len (by rw [List.map_rotate, ha_map, hr])]
    exact h a r _ _ (fun _ _ hlt ↦ (u.support.orderEmbOfFin ha_len).strictMono hlt)
      (fun _ _ hlt ↦ (v.support.orderEmbOfFin har_len).strictMono hlt)

theorem IsCyclicQuasisymmetric.coeff_eq_of_isRotated {f : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) {u v : ℕ+ →₀ ℕ}
    (h : (Quasisymmetric.suppVals u).IsRotated (Quasisymmetric.suppVals v)) :
    coeff u f = coeff v f := isCyclicQuasisymmetric_iff_suppVals.mp hf u v h
/-- Every cyclically quasisymmetric formal power series is quasisymmetric. -/
theorem IsCyclicQuasisymmetric.isQuasisymmetricSeries {f : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) : IsQuasisymmetricSeries f :=
  isQuasisymmetricSeries_iff_suppVals.mpr
    fun _ _ h ↦ hf.coeff_eq_of_isRotated (h ▸ List.IsRotated.refl _)
theorem isCyclicQuasisymmetric_zero : IsCyclicQuasisymmetric (0 : MvPowerSeries ℕ+ R) :=
  fun _ _ _ ↦ rfl
theorem isCyclicQuasisymmetric_C (r : R) : IsCyclicQuasisymmetric (C r : MvPowerSeries ℕ+ R) :=
  isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ by
    classical
    have hnil : u = 0 ↔ v = 0 := by
      rw [← Quasisymmetric.suppVals_eq_nil_iff, ← Quasisymmetric.suppVals_eq_nil_iff]
      exact ⟨fun hu ↦ (List.isRotated_nil_iff'.mp (hu ▸ huv)).symm,
        fun hv ↦ List.isRotated_nil_iff.mp (hv ▸ huv)⟩
    simp only [coeff_C, hnil]
theorem isCyclicQuasisymmetric_one : IsCyclicQuasisymmetric (1 : MvPowerSeries ℕ+ R) := by
  simpa using isCyclicQuasisymmetric_C (1 : R)
theorem IsCyclicQuasisymmetric.add {f g : MvPowerSeries ℕ+ R} (hf : IsCyclicQuasisymmetric f)
    (hg : IsCyclicQuasisymmetric g) : IsCyclicQuasisymmetric (f + g) :=
  isCyclicQuasisymmetric_iff_suppVals.mpr fun _ _ h ↦ by
    rw [map_add, map_add, hf.coeff_eq_of_isRotated h, hg.coeff_eq_of_isRotated h]
theorem IsCyclicQuasisymmetric.smul {f : MvPowerSeries ℕ+ R} (c : R)
    (hf : IsCyclicQuasisymmetric f) : IsCyclicQuasisymmetric (c • f) :=
  isCyclicQuasisymmetric_iff_suppVals.mpr fun _ _ h ↦ by
    rw [(coeff _).map_smul, (coeff _).map_smul, hf.coeff_eq_of_isRotated h]
theorem IsCyclicQuasisymmetric.neg {R' : Type*} [Ring R'] {f : MvPowerSeries ℕ+ R'}
    (hf : IsCyclicQuasisymmetric f) : IsCyclicQuasisymmetric (-f) :=
  isCyclicQuasisymmetric_iff_suppVals.mpr fun _ _ h ↦ by
    rw [map_neg, map_neg, hf.coeff_eq_of_isRotated h]
theorem IsCyclicQuasisymmetric.sub {R' : Type*} [Ring R'] {f g : MvPowerSeries ℕ+ R'}
    (hf : IsCyclicQuasisymmetric f) (hg : IsCyclicQuasisymmetric g) :
    IsCyclicQuasisymmetric (f - g) := isCyclicQuasisymmetric_iff_suppVals.mpr fun _ _ h ↦ by
  rw [map_sub, map_sub, hf.coeff_eq_of_isRotated h, hg.coeff_eq_of_isRotated h]

private theorem equivMapDomain_symm_cancel (σ : Equiv.Perm ℕ+) (p : ℕ+ →₀ ℕ) :
    Finsupp.equivMapDomain σ (Finsupp.equivMapDomain σ.symm p) = p := by
  ext x; simp [Finsupp.equivMapDomain_apply]
private theorem equivMapDomain_symm_cancel_left (σ : Equiv.Perm ℕ+) (p : ℕ+ →₀ ℕ) :
    Finsupp.equivMapDomain σ.symm (Finsupp.equivMapDomain σ p) = p := by
  ext x; simp [Finsupp.equivMapDomain_apply]
private theorem equivMapDomain_add (σ : Equiv.Perm ℕ+) (p q : ℕ+ →₀ ℕ) :
    Finsupp.equivMapDomain σ (p + q) = Finsupp.equivMapDomain σ p + Finsupp.equivMapDomain σ q := by
  ext x; simp [Finsupp.equivMapDomain_apply]

private def pnatIccEquivFin (s : ℕ) : {x : ℕ+ // x ∈ Quasisymmetric.pnatIcc s} ≃ Fin s where
  toFun x := ⟨(x.1 : ℕ) - 1, by have := Quasisymmetric.mem_pnatIcc.mp x.2; have := x.1.pos; omega⟩
  invFun k := ⟨k.1.succPNat, Quasisymmetric.mem_pnatIcc.mpr (by rw [Nat.succPNat_coe]; exact k.2)⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    change ((x.1 : ℕ) - 1).succ = (x.1 : ℕ); have := x.1.pos; omega))
  right_inv k := Fin.ext (by simp [Nat.succPNat_coe])
private def rotStepPerm (s : ℕ) (hs : 0 < s) : Equiv.Perm ℕ+ :=
  have : NeZero s := ⟨hs.ne'⟩
  Equiv.Perm.ofSubtype ((pnatIccEquivFin s).symm.permCongr (Equiv.addRight (1 : Fin s)).symm)
private theorem rotStepPerm_symm_apply_le {s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k < s) :
    (rotStepPerm s hs).symm k.succPNat = ((k + 1) % s).succPNat := by
  have : NeZero s := ⟨hs.ne'⟩; rw [Equiv.symm_apply_eq, rotStepPerm]
  have hmem : ((k + 1) % s).succPNat ∈ Quasisymmetric.pnatIcc s :=
    Quasisymmetric.mem_pnatIcc.mpr (by rw [Nat.succPNat_coe]; exact Nat.mod_lt _ hs)
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hmem]
  have hval : pnatIccEquivFin s ⟨((k + 1) % s).succPNat, hmem⟩ = ⟨k, hk⟩ + (1 : Fin s) :=
    Fin.ext (by simp [pnatIccEquivFin, Nat.succPNat_coe, Fin.val_add, Nat.add_mod_mod])
  have hadd : (Equiv.addRight (1 : Fin s)).symm (⟨k, hk⟩ + (1 : Fin s)) = ⟨k, hk⟩ :=
    Equiv.symm_apply_apply (Equiv.addRight (1 : Fin s)) ⟨k, hk⟩
  rw [Equiv.permCongr_apply, Equiv.symm_symm]
  change k.succPNat = ((pnatIccEquivFin s).symm ((Equiv.addRight (1 : Fin s)).symm
    (pnatIccEquivFin s ⟨((k + 1) % s).succPNat, hmem⟩))).1
  rw [hval, hadd]; rfl
private theorem rotStepPerm_symm_apply_gt {s : ℕ} (hs : 0 < s) {x : ℕ+} (hx : s < (x : ℕ)) :
    (rotStepPerm s hs).symm x = x := by
  rw [Equiv.symm_apply_eq, rotStepPerm]
  exact (Equiv.Perm.ofSubtype_apply_of_not_mem _
    (fun h ↦ absurd (Quasisymmetric.mem_pnatIcc.mp h) (not_le.mpr hx))).symm

private theorem isRotated_suppVals_rotStepPerm {s : ℕ} (hs : 0 < s) {p : ℕ+ →₀ ℕ}
    (hp : p.support ⊆ Quasisymmetric.pnatIcc s) : (Quasisymmetric.suppVals p).IsRotated
      (Quasisymmetric.suppVals (Finsupp.equivMapDomain (rotStepPerm s hs) p)) := by
  have hsub : (Finsupp.equivMapDomain (rotStepPerm s hs) p).support ⊆
      Quasisymmetric.pnatIcc s := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hx; by_contra hnot
    rw [rotStepPerm_symm_apply_gt hs (lt_of_not_ge (mt Quasisymmetric.mem_pnatIcc.mpr hnot))] at hx
    exact hx (Finsupp.notMem_support_iff.mp fun hm ↦ hnot (hp hm))
  let emb : Fin s → ℕ+ := fun k ↦ k.1.succPNat
  have heq : ∀ {q : ℕ+ →₀ ℕ}, q.support ⊆ Quasisymmetric.pnatIcc s →
      Quasisymmetric.suppVals q = (List.ofFn fun k : Fin s ↦ q (emb k)).filter (· ≠ 0) :=
    fun {q} hq ↦ by
      let idx := List.ofFn emb
      have hpair : (idx.filter (fun x ↦ decide (q x ≠ 0))).Pairwise (· < ·) :=
        List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j hi hj hlt ↦ by
          simp only [idx, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
          exact Nat.succPNat_strictMono hlt)
      have hfin : (idx.filter (fun x ↦ decide (q x ≠ 0))).toFinset = q.support := by
        ext x; simp only [idx, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finsupp.mem_support_iff, List.mem_ofFn]
        refine ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨⟨⟨(x : ℕ) - 1, by
          have := Quasisymmetric.mem_pnatIcc.mp (hq (Finsupp.mem_support_iff.mpr hne))
          have := x.pos; omega⟩, Subtype.ext (by
          change ((x : ℕ) - 1).succ = (x : ℕ); have := x.pos; omega)⟩, hne⟩⟩
      have hsort : q.support.sort (· ≤ ·) = idx.filter (fun x ↦ decide (q x ≠ 0)) := by
        rw [← hfin]; exact (List.toFinset_sort (· ≤ ·) hpair.nodup).mpr (hpair.imp le_of_lt)
      have hmap : (List.ofFn fun k : Fin s ↦ q (emb k)) = idx.map (⇑q) := by
        simp only [idx, List.map_ofFn]; rfl
      rw [Quasisymmetric.suppVals_def, hsort, hmap, List.filter_map]; rfl
  rw [heq hp, heq hsub]
  have hrot : (List.ofFn fun k : Fin s ↦ (Finsupp.equivMapDomain (rotStepPerm s hs) p) (emb k)) =
      (List.ofFn fun k : Fin s ↦ p (emb k)).rotate 1 := by
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_; simp only [List.length_ofFn] at hk₁
    simp [emb, Finsupp.equivMapDomain_apply, rotStepPerm_symm_apply_le hs hk₁]
  rw [hrot]; cases l : (List.ofFn fun k : Fin s ↦ p (emb k)) with
  | nil => simp
  | cons a t =>
    simp only [List.rotate_cons_succ, List.rotate_zero, List.filter_cons, List.filter_append]
    by_cases ha : decide (a ≠ 0)
    · simp only [ha, ↓reduceIte]; exact ⟨1, by simp⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
      exact List.IsRotated.refl _

private theorem equivMapDomain_rotStepPerm_canonicalFinsupp {n : ℕ} (hn : 0 < n)
    (α : Composition n) : let hs : 0 < α.length := α.length_pos_of_pos hn
    Finsupp.equivMapDomain (rotStepPerm α.length hs) (Quasisymmetric.canonicalFinsupp α) =
      Quasisymmetric.canonicalFinsupp (Composition.rotate α 1) := by
  intro hs; ext x; rw [Finsupp.equivMapDomain_apply]
  by_cases hx : (x : ℕ) ≤ α.length
  · have hk : (x : ℕ) - 1 < α.length := by have := x.pos; omega
    have hx_eq : x = ((x : ℕ) - 1).succPNat := Subtype.ext (by
      change (x : ℕ) = (((x : ℕ) - 1).succPNat : ℕ); rw [Nat.succPNat_coe]; have := x.pos; omega)
    conv_lhs => rw [hx_eq, rotStepPerm_symm_apply_le hs hk]
    let k1 : Fin (Composition.rotate α 1).length :=
      ⟨(x : ℕ) - 1, by rw [Composition.rotate_length]; exact hk⟩
    let k2 : Fin α.length := ⟨((x : ℕ) - 1 + 1) % α.length, Nat.mod_lt _ hs⟩
    have h1 : Quasisymmetric.canonicalFinsupp (Composition.rotate α 1) x =
        (Composition.rotate α 1).blocksFun k1 := by
      rw [Quasisymmetric.canonicalFinsupp_def, hx_eq]
      exact Quasisymmetric.finsuppOfComp_apply_self (fun _ _ h ↦ Nat.succ_lt_succ h) k1
    have h2 : Quasisymmetric.canonicalFinsupp α (((x : ℕ) - 1 + 1) % α.length).succPNat =
        α.blocksFun k2 := by
      rw [Quasisymmetric.canonicalFinsupp_def]
      exact Quasisymmetric.finsuppOfComp_apply_self (fun _ _ h ↦ Nat.succ_lt_succ h) k2
    rw [h2, h1]; change α.blocks[k2.1] = (Composition.rotate α 1).blocks[k1.1]
    simp only [Composition.rotate_blocks, List.getElem_rotate, Composition.blocks_length, k1, k2]
  · rw [not_le] at hx; rw [rotStepPerm_symm_apply_gt hs hx]
    have hnot : ∀ m, m = α.length →
        x ∉ Set.range (fun k : Fin m ↦ (⟨k.1 + 1, Nat.succ_pos k.1⟩ : ℕ+)) := fun m hm ⟨k, heq⟩ ↦
      by have := congrArg PNat.val heq; change k.1 + 1 = (x : ℕ) at this; omega
    rw [Quasisymmetric.canonicalFinsupp_def, Quasisymmetric.canonicalFinsupp_def,
      Quasisymmetric.finsuppOfComp_apply_of_notMem_range (hnot _ rfl),
      Quasisymmetric.finsuppOfComp_apply_of_notMem_range (hnot _ (Composition.rotate_length α 1))]

private theorem coeff_mul_canonicalFinsupp_rotate_one {f g : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) (hg : IsCyclicQuasisymmetric g) {n : ℕ} (hn : 0 < n)
    (α : Composition n) : coeff (Quasisymmetric.canonicalFinsupp α) (f * g) =
      coeff (Quasisymmetric.canonicalFinsupp (Composition.rotate α 1)) (f * g) := by
  classical
  have hs : 0 < α.length := α.length_pos_of_pos hn; let ρ := rotStepPerm α.length hs
  have hsupp : (Quasisymmetric.canonicalFinsupp α).support ⊆ Quasisymmetric.pnatIcc α.length := by
    rw [Quasisymmetric.canonicalFinsupp_def, Quasisymmetric.support_finsuppOfComp
      (f := fun k : Fin α.length ↦ (⟨k.1 + 1, Nat.succ_pos k.1⟩ : ℕ+))
      fun _ _ h ↦ Nat.succ_lt_succ h]
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Quasisymmetric.mem_pnatIcc.mpr k.2
  have hadd : ∀ {p q w : ℕ+ →₀ ℕ}, p + q = w → w.support ⊆ Quasisymmetric.pnatIcc α.length →
      p.support ⊆ Quasisymmetric.pnatIcc α.length := fun {p q w} hpq hw x hx ↦ hw (by
    rw [Finsupp.mem_support_iff] at hx ⊢; intro h0
    exact hx (Nat.eq_zero_of_add_eq_zero_right (by rw [← Finsupp.add_apply, hpq, h0])))
  rw [coeff_mul, coeff_mul]; refine Finset.sum_nbij'
    (fun pq ↦ (Finsupp.equivMapDomain ρ pq.1, Finsupp.equivMapDomain ρ pq.2))
    (fun pq ↦ (Finsupp.equivMapDomain ρ.symm pq.1, Finsupp.equivMapDomain ρ.symm pq.2))
    (fun ⟨p, q⟩ hpq ↦ by
      rw [Finset.mem_antidiagonal] at hpq ⊢; rw [← equivMapDomain_add, hpq]
      exact equivMapDomain_rotStepPerm_canonicalFinsupp hn α)
    (fun ⟨r, w⟩ hrw ↦ by
      rw [Finset.mem_antidiagonal] at hrw ⊢; rw [← equivMapDomain_add, hrw,
        ← equivMapDomain_rotStepPerm_canonicalFinsupp hn α, equivMapDomain_symm_cancel_left ρ])
    (fun ⟨p, q⟩ _ ↦ Prod.ext (equivMapDomain_symm_cancel_left ρ p)
      (equivMapDomain_symm_cancel_left ρ q))
    (fun ⟨r, w⟩ _ ↦ Prod.ext (equivMapDomain_symm_cancel ρ r) (equivMapDomain_symm_cancel ρ w))
    (fun ⟨p, q⟩ hpq ↦ by
      have hpq' := Finset.mem_antidiagonal.mp hpq
      rw [hf.coeff_eq_of_isRotated (isRotated_suppVals_rotStepPerm hs (hadd hpq' hsupp)),
        hg.coeff_eq_of_isRotated
          (isRotated_suppVals_rotStepPerm hs (hadd (add_comm p q ▸ hpq') hsupp))])

private theorem coeff_mul_canonicalFinsupp_rotate {f g : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) (hg : IsCyclicQuasisymmetric g)
    {n : ℕ} (hn : 0 < n) (α : Composition n) (r : ℕ) :
    coeff (Quasisymmetric.canonicalFinsupp α) (f * g) =
      coeff (Quasisymmetric.canonicalFinsupp (Composition.rotate α r)) (f * g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih, show Composition.rotate α (r + 1) = Composition.rotate (Composition.rotate α r) 1 from
      (Composition.rotate_rotate α r 1).symm]
    exact coeff_mul_canonicalFinsupp_rotate_one hf hg hn (Composition.rotate α r)

/-- Closure of `MvPowerSeries.IsCyclicQuasisymmetric` under Cauchy multiplication. -/
theorem IsCyclicQuasisymmetric.mul {f g : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) (hg : IsCyclicQuasisymmetric g) :
    IsCyclicQuasisymmetric (f * g) := by
  have hq : IsQuasisymmetricSeries (f * g) :=
    hf.isQuasisymmetricSeries.mul hg.isQuasisymmetricSeries
  refine isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ ?_
  rcases Nat.eq_zero_or_pos u.degree with h0 | hn
  · have hu0 : u = 0 := (Finsupp.degree_eq_zero_iff u).mp h0
    have hv0 : v = 0 := Quasisymmetric.suppVals_eq_nil_iff.mp
      (List.isRotated_nil_iff'.mp (by simpa [hu0] using huv)).symm
    rw [hu0, hv0]
  · rcases huv with ⟨r, hr⟩; let α := Quasisymmetric.compOfFinsupp u
    have h1 : coeff u (f * g) = coeff (Quasisymmetric.canonicalFinsupp α) (f * g) :=
      hq.coeff_eq_of_suppVals_eq ((Quasisymmetric.suppVals_canonicalFinsupp α).trans
        (Quasisymmetric.blocks_compOfFinsupp u)).symm
    have h2 : coeff (Quasisymmetric.canonicalFinsupp (Composition.rotate α r)) (f * g) =
        coeff v (f * g) :=
      hq.coeff_eq_of_suppVals_eq
        ((Quasisymmetric.suppVals_canonicalFinsupp (Composition.rotate α r)).trans
        (by rw [Composition.rotate_blocks, Quasisymmetric.blocks_compOfFinsupp, hr]))
    exact h1.trans ((coeff_mul_canonicalFinsupp_rotate hf hg hn α r).trans h2)

theorem IsCyclicQuasisymmetric.homogeneousComponent {f : MvPowerSeries ℕ+ R}
    (hf : IsCyclicQuasisymmetric f) (p : ℕ) : IsCyclicQuasisymmetric (f.homogeneousComponent p) :=
  isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ by
    have hdeg : u.degree = v.degree := by
      rw [← Quasisymmetric.sum_suppVals u, ← Quasisymmetric.sum_suppVals v, huv.perm.sum_eq]
    simp only [coeff_homogeneousComponent, hdeg]
    split_ifs <;> [exact hf.coeff_eq_of_isRotated huv; rfl]
theorem isCyclicQuasisymmetric_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries ℕ+ R)
    (hf : ∀ i ∈ s, IsCyclicQuasisymmetric (f i)) : IsCyclicQuasisymmetric (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun g ↦ IsCyclicQuasisymmetric g) (fun _ _ ha hb ↦ ha.add hb)
    isCyclicQuasisymmetric_zero hf

end CyclicQuasisymmetricSeries

section SymmetricSeries
variable {R : Type*} [Semiring R]

/-- `f : MvPowerSeries ℕ+ R` is symmetric if it is invariant under all finitary permutations of
the variables `ℕ+`. -/
def IsSymmetricSeries (f : MvPowerSeries ℕ+ R) : Prop :=
  ∀ (σ : Equiv.Perm ℕ+), {x : ℕ+ | σ x ≠ x}.Finite →
    ∀ u : ℕ+ →₀ ℕ, coeff (Finsupp.equivMapDomain σ u) f = coeff u f
/-- Definitional unfolding of `MvPowerSeries.IsSymmetricSeries`. -/
theorem isSymmetricSeries_def (f : MvPowerSeries ℕ+ R) :
    IsSymmetricSeries f = (∀ (σ : Equiv.Perm ℕ+), {x : ℕ+ | σ x ≠ x}.Finite →
      ∀ u : ℕ+ →₀ ℕ, coeff (Finsupp.equivMapDomain σ u) f = coeff u f) := by rfl

/-- Over any commutative semiring, `IsSymmetricSeries f` is equivalent to `rename σ f = f` for all
finitary permutations `σ` of `ℕ+`. -/
theorem isSymmetricSeries_iff_rename {R' : Type*} [CommSemiring R'] {f : MvPowerSeries ℕ+ R'} :
    IsSymmetricSeries f ↔ ∀ (σ : Equiv.Perm ℕ+), {x : ℕ+ | σ x ≠ x}.Finite → rename σ f = f := by
  constructor
  · intro hf σ hfin; ext v; let u := Finsupp.equivMapDomain σ.symm v
    have huv : Finsupp.equivMapDomain σ u = v := equivMapDomain_symm_cancel σ v
    have hemb : Finsupp.embDomain σ.toEmbedding u = v := by
      simpa [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain] using huv
    conv_lhs => rw [← hemb]
    change coeff (Finsupp.embDomain σ.toEmbedding u) (rename σ.toEmbedding f) = coeff v f
    rw [coeff_embDomain_rename, ← huv, hf σ hfin u]
  · intro h σ hfin u
    have hren := congrArg (coeff (Finsupp.equivMapDomain σ u)) (h σ hfin)
    have hcomb : Finsupp.equivMapDomain σ u = Finsupp.embDomain σ.toEmbedding u := by
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]; rfl
    rw [← hren, hcomb]; exact coeff_embDomain_rename (R := R') σ.toEmbedding f u

/-- Every symmetric formal power series is cyclically quasisymmetric. -/
theorem IsSymmetricSeries.isCyclicQuasisymmetric {f : MvPowerSeries ℕ+ R} (hf : IsSymmetricSeries f)
    :
    IsCyclicQuasisymmetric f := by
  classical
  refine isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ ?_; rcases huv with ⟨r, hr⟩
  let s := u.support.sort (· ≤ ·); let t := v.support.sort (· ≤ ·); let m := s.length
  have hlen : s.length = t.length := by
    have hs : s.length = (Quasisymmetric.suppVals u).length := by
      simp [s, Quasisymmetric.suppVals_def]
    have ht : t.length = (Quasisymmetric.suppVals v).length := by
      simp [t, Quasisymmetric.suppVals_def]
    rw [hs, ht, ← hr, List.length_rotate]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hu0 : u = 0 := by
      rw [← Quasisymmetric.suppVals_eq_nil_iff, ← List.length_eq_zero_iff]
      simpa [s, m, Quasisymmetric.suppVals_def] using hm
    have hv0 : v = 0 := by
      rw [← Quasisymmetric.suppVals_eq_nil_iff, ← List.length_eq_zero_iff]
      simpa [t, m, Quasisymmetric.suppVals_def] using hlen.symm.trans hm
    rw [hu0, hv0]
  · have : NeZero m := ⟨hm.ne'⟩
    let rotIdx : Fin m ≃ Fin m := Equiv.addRight ⟨r % m, Nat.mod_lt _ hm⟩
    let S : Finset ℕ+ := u.support ∪ v.support
    let i0 : Fin m → ↥S := fun j ↦ ⟨s[(rotIdx j).1]'(Fin.isLt _),
      Finset.mem_union_left _ ((u.support.mem_sort (· ≤ ·)).mp (List.getElem_mem _))⟩
    let j0 : Fin m → ↥S := fun j ↦ ⟨t[j.1]'(lt_of_lt_of_eq j.2 hlen),
      Finset.mem_union_right _ ((v.support.mem_sort (· ≤ ·)).mp (List.getElem_mem _))⟩
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair i0 j0
      (fun _ _ hab ↦ rotIdx.injective (Fin.ext
        (u.support.sortedLT_sort.pairwise.nodup.getElem_inj_iff.mp (congrArg Subtype.val hab))))
      (fun _ _ hab ↦ Fin.ext
        (v.support.sortedLT_sort.pairwise.nodup.getElem_inj_iff.mp (congrArg Subtype.val hab)))
    let σ : Equiv.Perm ℕ+ := Equiv.Perm.ofSubtype τ
    have hfin : {x : ℕ+ | σ x ≠ x}.Finite := S.finite_toSet.subset fun x hx ↦ by
      by_contra hnot; exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem τ hnot)
    have hσ_map : ∀ j : Fin m, σ (i0 j).1 = (j0 j).1 := fun j ↦ by
      change (Equiv.Perm.ofSubtype τ) (i0 j).1 = (j0 j).1
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ (i0 j).2]; exact congrArg Subtype.val (hτ j)
    have hu_eq_v : ∀ j : Fin m, u (i0 j).1 = v (j0 j).1 := fun j ↦ by
      have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) hr
      have hlt_v : j.1 < (Quasisymmetric.suppVals v).length := by
        simpa [Quasisymmetric.length_suppVals, t, m] using lt_of_lt_of_eq j.2 hlen
      have hlt_u : j.1 < ((Quasisymmetric.suppVals u).rotate r).length := by
        simpa [Quasisymmetric.length_suppVals, s, m] using j.2
      rw [List.getElem?_eq_getElem hlt_u, List.getElem?_eq_getElem hlt_v, Option.some.injEq,
        List.getElem_rotate] at hget
      simpa [i0, j0, rotIdx, Fin.val_add, s, t, m, Quasisymmetric.suppVals_def] using hget
    have hmap : Finsupp.equivMapDomain σ u = v := by
      ext y; rw [Finsupp.equivMapDomain_apply]; by_cases hy : y ∈ v.support
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((v.support.mem_sort (· ≤ ·)).mpr hy)
        let j : Fin m := ⟨k, lt_of_lt_of_eq hk hlen.symm⟩
        rw [(Equiv.symm_apply_eq σ).mpr (hσ_map j).symm, hu_eq_v j]
      · rw [Finsupp.notMem_support_iff.mp hy]; refine Finsupp.notMem_support_iff.mp fun hx ↦ hy ?_
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((u.support.mem_sort (· ≤ ·)).mpr hx)
        let q : Fin m := rotIdx.symm ⟨k, hk⟩
        have hq : (i0 q).1 = σ.symm y := by
          change s[(rotIdx (rotIdx.symm ⟨k, hk⟩)).1] = σ.symm y
          simpa only [Equiv.apply_symm_apply] using hkeq
        rw [show y = σ (i0 q).1 from by rw [hq, Equiv.apply_symm_apply], hσ_map q]
        exact (v.support.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    rw [← hmap, hf σ hfin u]

theorem IsSymmetricSeries.isQuasisymmetricSeries {f : MvPowerSeries ℕ+ R} (hf : IsSymmetricSeries f)
    :
    IsQuasisymmetricSeries f := hf.isCyclicQuasisymmetric.isQuasisymmetricSeries
theorem isSymmetricSeries_zero : IsSymmetricSeries (0 : MvPowerSeries ℕ+ R) := fun _ _ _ ↦ rfl
theorem isSymmetricSeries_C (r : R) : IsSymmetricSeries (C r : MvPowerSeries ℕ+ R) := fun σ _ u ↦ by
  classical
  have h0 : Finsupp.equivMapDomain σ u = 0 ↔ u = 0 := ⟨fun h ↦ by
    have h1 := congrArg (Finsupp.equivMapDomain σ.symm) h
    rwa [equivMapDomain_symm_cancel_left σ, Finsupp.equivMapDomain_zero] at h1,
    fun h ↦ by simp [h]⟩
  simp only [coeff_C, h0]
theorem isSymmetricSeries_one : IsSymmetricSeries (1 : MvPowerSeries ℕ+ R) := by
  simpa using isSymmetricSeries_C (1 : R)
theorem IsSymmetricSeries.add {f g : MvPowerSeries ℕ+ R} (hf : IsSymmetricSeries f)
    (hg : IsSymmetricSeries g) :
    IsSymmetricSeries (f + g) := fun σ hfin u ↦ by rw [map_add, map_add, hf σ hfin u, hg σ hfin u]
theorem IsSymmetricSeries.smul {f : MvPowerSeries ℕ+ R} (c : R) (hf : IsSymmetricSeries f) :
    IsSymmetricSeries (c • f) := fun σ hfin u ↦ by
  rw [(coeff _).map_smul, (coeff _).map_smul, hf σ hfin u]
theorem IsSymmetricSeries.neg {R' : Type*} [Ring R'] {f : MvPowerSeries ℕ+ R'}
    (hf : IsSymmetricSeries f) :
    IsSymmetricSeries (-f) := fun σ hfin u ↦ by rw [map_neg, map_neg, hf σ hfin u]
theorem IsSymmetricSeries.sub {R' : Type*} [Ring R'] {f g : MvPowerSeries ℕ+ R'}
    (hf : IsSymmetricSeries f) (hg : IsSymmetricSeries g) : IsSymmetricSeries (f - g) :=
      fun σ hfin u ↦ by
  rw [map_sub, map_sub, hf σ hfin u, hg σ hfin u]
theorem IsSymmetricSeries.mul {f g : MvPowerSeries ℕ+ R} (hf : IsSymmetricSeries f)
    (hg : IsSymmetricSeries g) :
    IsSymmetricSeries (f * g) := by
  classical
  intro σ hfin u; rw [coeff_mul, coeff_mul]; refine Finset.sum_nbij'
    (fun pq ↦ (Finsupp.equivMapDomain σ.symm pq.1, Finsupp.equivMapDomain σ.symm pq.2))
    (fun rs ↦ (Finsupp.equivMapDomain σ rs.1, Finsupp.equivMapDomain σ rs.2))
    (fun ⟨p, q⟩ hpq ↦ by
      rw [Finset.mem_antidiagonal] at hpq ⊢; dsimp only at hpq ⊢
      rw [← equivMapDomain_add, hpq, equivMapDomain_symm_cancel_left σ u])
    (fun ⟨r, s⟩ hrs ↦ by
      rw [Finset.mem_antidiagonal] at hrs ⊢; dsimp only at hrs ⊢; rw [← equivMapDomain_add, hrs])
    (fun ⟨p, q⟩ _ ↦ Prod.ext (equivMapDomain_symm_cancel σ p) (equivMapDomain_symm_cancel σ q))
    (fun ⟨r, s⟩ _ ↦ Prod.ext (equivMapDomain_symm_cancel_left σ r)
      (equivMapDomain_symm_cancel_left σ s))
    (fun ⟨p, q⟩ _ ↦ by
      have h1 := hf σ hfin (Finsupp.equivMapDomain σ.symm p)
      have h2 := hg σ hfin (Finsupp.equivMapDomain σ.symm q)
      rw [equivMapDomain_symm_cancel] at h1 h2; rw [h1, h2])
theorem IsSymmetricSeries.homogeneousComponent {f : MvPowerSeries ℕ+ R} (hf : IsSymmetricSeries f)
    (p : ℕ) :
    IsSymmetricSeries (f.homogeneousComponent p) := fun σ hfin u ↦ by
  have hdeg : (Finsupp.equivMapDomain σ u).degree = u.degree := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  simp only [coeff_homogeneousComponent, hdeg]; split_ifs <;> [exact hf σ hfin u; rfl]
theorem isSymmetricSeries_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries ℕ+ R)
    (hf : ∀ i ∈ s, IsSymmetricSeries (f i)) : IsSymmetricSeries (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun g ↦ IsSymmetricSeries g)
    (fun _ _ ha hb ↦ ha.add hb) isSymmetricSeries_zero hf

end SymmetricSeries
end MvPowerSeries

/-! ### 2. Graded Rings `cQSym R`, `Sym R`, and Homogeneous Submodules -/

namespace Quasisymmetric

private theorem isHomogeneous_zero {σ R : Type*} [Semiring R] (n : ℕ) :
    (0 : MvPowerSeries σ R).IsHomogeneous n := fun {d} hd ↦ by simp at hd
private theorem isHomogeneous_smul {σ R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    {f : MvPowerSeries σ R} (hf : f.IsHomogeneous n) : (c • f).IsHomogeneous n := fun {d} hd ↦
  hf fun h0 ↦ hd (by rw [(MvPowerSeries.coeff d).map_smul, h0, smul_zero])
private theorem isHomogeneous_one {σ R : Type*} [Semiring R] :
    (1 : MvPowerSeries σ R).IsHomogeneous 0 := fun {d} hd ↦ by
  classical
  rw [MvPowerSeries.coeff_one] at hd
  split_ifs at hd with h0 <;> [rw [h0, map_zero]; exact absurd rfl hd]
private theorem isHomogeneous_sum {ι σ R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MvPowerSeries σ R) {n : ℕ} (hf : ∀ i ∈ s, (f i).IsHomogeneous n) :
    (∑ i ∈ s, f i).IsHomogeneous n :=
  Finset.sum_induction f (fun g ↦ g.IsHomogeneous n)
    (fun _ _ ha hb ↦ MvPowerSeries.IsHomogeneous.add ha hb) (isHomogeneous_zero n) hf

/-- The graded `R`-subalgebra $\mathrm{cQSym}(R) \subseteq R[[x_1, x_2, \dots]]$ of bounded-degree
cyclically quasisymmetric formal power series. -/
def cQSym (R : Type*) [CommSemiring R] : Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R |
    MvPowerSeries.IsCyclicQuasisymmetric f ∧ MvPowerSeries.IsBoundedDegree f}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  algebraMap_mem' r := by
    rw [← MvPowerSeries.c_eq_algebraMap]
    exact ⟨MvPowerSeries.isCyclicQuasisymmetric_C r, MvPowerSeries.isBoundedDegree_C r⟩

@[simp] theorem mem_cQSym_iff {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ+ R} :
    f ∈ cQSym R ↔
      MvPowerSeries.IsCyclicQuasisymmetric f ∧ MvPowerSeries.IsBoundedDegree f := Iff.rfl
/-- `cQSym R` is a subalgebra of `QSym R`. -/
theorem cQSym_le_QSym (R : Type*) [CommSemiring R] : cQSym R ≤ QSym R := fun _ hf ↦
  mem_QSym_iff.mpr ⟨hf.1.isQuasisymmetricSeries, hf.2⟩

namespace cQSym
/-- Canonical `R`-algebra embedding $\mathrm{cQSym}(R) \hookrightarrow \mathrm{QSym}(R)$. -/
def toQSym (R : Type*) [CommSemiring R] : cQSym R →ₐ[R] QSym R :=
  Subalgebra.inclusion (cQSym_le_QSym R)
theorem toQSym_injective (R : Type*) [CommSemiring R] : Function.Injective (toQSym R) :=
  Subalgebra.inclusion_injective (cQSym_le_QSym R)
section
variable {R : Type*} [CommSemiring R]
theorem isCyclicQuasisymmetric (f : cQSym R) :
    MvPowerSeries.IsCyclicQuasisymmetric (f : MvPowerSeries ℕ+ R) :=
  f.2.1
theorem isBoundedDegree (f : cQSym R) :
    MvPowerSeries.IsBoundedDegree (f : MvPowerSeries ℕ+ R) := f.2.2
theorem ext_coeff {f g : cQSym R} (h : ∀ u : ℕ+ →₀ ℕ, MvPowerSeries.coeff u
    (f : MvPowerSeries ℕ+ R) = MvPowerSeries.coeff u (g : MvPowerSeries ℕ+ R)) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)
@[simp] theorem coe_toQSym (f : cQSym R) :
    ((toQSym R f : QSym R) : MvPowerSeries ℕ+ R) = (f : MvPowerSeries ℕ+ R) := by rfl
theorem homogeneousComponent_mem (f : cQSym R) (p : ℕ) :
    MvPowerSeries.homogeneousComponent p (f : MvPowerSeries ℕ+ R) ∈ cQSym R :=
  ⟨(cQSym.isCyclicQuasisymmetric f).homogeneousComponent p,
    MvPowerSeries.isBoundedDegree_homogeneousComponent _ p⟩
/-- Projection of an element of `cQSym R` onto its degree-`p` homogeneous component. -/
def homogeneousComponent (p : ℕ) : cQSym R →ₗ[R] cQSym R where
  toFun f := ⟨MvPowerSeries.homogeneousComponent p f.1, homogeneousComponent_mem f p⟩
  map_add' f g := Subtype.ext (map_add (MvPowerSeries.homogeneousComponent p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (MvPowerSeries.homogeneousComponent p) c f.1)
@[simp] theorem coe_homogeneousComponent (p : ℕ) (f : cQSym R) :
    (homogeneousComponent p f : MvPowerSeries ℕ+ R) =
      MvPowerSeries.homogeneousComponent p (f : MvPowerSeries ℕ+ R) := by rfl
theorem coeff_homogeneousComponent (p : ℕ) (u : ℕ+ →₀ ℕ) (f : cQSym R) :
    MvPowerSeries.coeff u (homogeneousComponent p f : MvPowerSeries ℕ+ R) =
      if u.degree = p then MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) else 0 :=
  MvPowerSeries.coeff_homogeneousComponent p u f.1
theorem eq_sum_homogeneousComponent_of_le (f : cQSym R) {N : ℕ}
    (hN : ∀ u : ℕ+ →₀ ℕ, N < u.degree → MvPowerSeries.coeff u (f : MvPowerSeries ℕ+ R) = 0) :
    f = ∑ p ∈ Finset.range (N + 1), homogeneousComponent p f := by
  apply toQSym_injective R; rw [map_sum]
  have hcomp : ∀ p : ℕ, toQSym R (homogeneousComponent p f) =
      QSym.homogeneousComponent p (toQSym R f) := fun p ↦ by apply QSym.ext_coeff; intro u; simp
  simp_rw [hcomp]; exact QSym.eq_sum_homogeneousComponent_of_le (toQSym R f) hN
theorem eq_sum_homogeneousComponent (f : cQSym R) :
    ∃ N : ℕ, f = ∑ p ∈ Finset.range (N + 1), homogeneousComponent p f :=
  let ⟨N, hN⟩ := (MvPowerSeries.isBoundedDegree_def _).mp (cQSym.isBoundedDegree f)
  ⟨N, eq_sum_homogeneousComponent_of_le f hN⟩
end
end cQSym

/-- The `R`-submodule $\mathrm{cQSym}_n(R)$ of degree-$n$ homogeneous cyclically quasisymmetric
formal power series. -/
def cQSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R | MvPowerSeries.IsCyclicQuasisymmetric f ∧ f.IsHomogeneous n}
  add_mem' ha hb := ⟨ha.1.add hb.1, MvPowerSeries.IsHomogeneous.add ha.2 hb.2⟩
  zero_mem' := ⟨MvPowerSeries.isCyclicQuasisymmetric_zero, isHomogeneous_zero n⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, isHomogeneous_smul c hf.2⟩
@[simp] theorem mem_cQSymHomogeneous_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPowerSeries ℕ+ R} :
    f ∈ cQSymHomogeneous R n ↔ MvPowerSeries.IsCyclicQuasisymmetric f ∧ f.IsHomogeneous n := Iff.rfl
theorem cQSymHomogeneous_le_QSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    cQSymHomogeneous R n ≤ QSymHomogeneous R n := fun _ hf ↦
  mem_QSymHomogeneous_iff.mpr ⟨hf.1.isQuasisymmetricSeries, hf.2⟩

namespace cQSymHomogeneous
/-- Canonical `R`-linear embedding $\mathrm{cQSym}_n(R) \hookrightarrow \mathrm{cQSym}(R)$. -/
def toCQSym (R : Type*) [CommSemiring R] (n : ℕ) : cQSymHomogeneous R n →ₗ[R] cQSym R where
  toFun f := ⟨f.1, f.2.1, MvPowerSeries.IsHomogeneous.isBoundedDegree f.2.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Canonical `R`-linear embedding $\mathrm{cQSym}_n(R) \hookrightarrow \mathrm{QSym}_n(R)$. -/
def toQSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    cQSymHomogeneous R n →ₗ[R] QSymHomogeneous R n :=
  Submodule.inclusion (cQSymHomogeneous_le_QSymHomogeneous R n)
section
variable {R : Type*} [CommSemiring R]
theorem isCyclicQuasisymmetric {n : ℕ} (f : cQSymHomogeneous R n) :
    MvPowerSeries.IsCyclicQuasisymmetric (f : MvPowerSeries ℕ+ R) := f.2.1
theorem isHomogeneous {n : ℕ} (f : cQSymHomogeneous R n) :
    (f : MvPowerSeries ℕ+ R).IsHomogeneous n := f.2.2
theorem ext_coeff {n : ℕ} {f g : cQSymHomogeneous R n} (h : ∀ u : ℕ+ →₀ ℕ, MvPowerSeries.coeff u
    (f : MvPowerSeries ℕ+ R) = MvPowerSeries.coeff u (g : MvPowerSeries ℕ+ R)) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)
@[simp] theorem coe_toCQSym {n : ℕ} (f : cQSymHomogeneous R n) :
    ((toCQSym R n f : cQSym R) : MvPowerSeries ℕ+ R) = f := by rfl
theorem toCQSym_injective (n : ℕ) : Function.Injective (toCQSym R n) := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : cQSym R ↦ (x : MvPowerSeries ℕ+ R)) h)
@[simp] theorem coe_toQSymHomogeneous {n : ℕ} (f : cQSymHomogeneous R n) :
    ((toQSymHomogeneous R n f : QSymHomogeneous R n) : MvPowerSeries ℕ+ R) = f := by rfl
theorem toQSymHomogeneous_injective (n : ℕ) : Function.Injective (toQSymHomogeneous R n) :=
  Submodule.inclusion_injective (cQSymHomogeneous_le_QSymHomogeneous R n)
@[simp] theorem toQSym_toQSymHomogeneous {n : ℕ} (f : cQSymHomogeneous R n) :
    QSymHomogeneous.toQSym R n (toQSymHomogeneous R n f) = cQSym.toQSym R (toCQSym R n f) := by
  apply QSym.ext_coeff; intro u; simp
/-- Graded multiplication $\mathrm{cQSym}_m(R) \times \mathrm{cQSym}_n(R) \to
\mathrm{cQSym}_{m+n}(R)$. -/
def mul {m n : ℕ} (f : cQSymHomogeneous R m) (g : cQSymHomogeneous R n) :
    cQSymHomogeneous R (m + n) :=
  ⟨f.1 * g.1, f.2.1.mul g.2.1, MvPowerSeries.IsHomogeneous.mul f.2.2 g.2.2⟩
@[simp] theorem coe_mul {m n : ℕ} (f : cQSymHomogeneous R m) (g : cQSymHomogeneous R n) :
    (mul f g : MvPowerSeries ℕ+ R) = (f : MvPowerSeries ℕ+ R) * (g : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem toCQSym_mul {m n : ℕ} (f : cQSymHomogeneous R m) (g : cQSymHomogeneous R n) :
    toCQSym R (m + n) (mul f g) = toCQSym R m f * toCQSym R n g := by
  apply cQSym.ext_coeff; intro u; simp
end
end cQSymHomogeneous

/-- The graded `R`-subalgebra $\mathrm{Sym}(R) \subseteq R[[x_1, x_2, \dots]]$ of bounded-degree
symmetric formal power series. -/
def Sym (R : Type*) [CommSemiring R] : Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R |
    MvPowerSeries.IsSymmetricSeries f ∧ MvPowerSeries.IsBoundedDegree f}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  algebraMap_mem' r := by
    rw [← MvPowerSeries.c_eq_algebraMap]
    exact ⟨MvPowerSeries.isSymmetricSeries_C r, MvPowerSeries.isBoundedDegree_C r⟩
@[simp] theorem mem_Sym_iff {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ+ R} :
    f ∈ Sym R ↔ MvPowerSeries.IsSymmetricSeries f ∧ MvPowerSeries.IsBoundedDegree f := Iff.rfl
/-- Every bounded-degree symmetric series is cyclically quasisymmetric:
$\mathrm{Sym}(R) \le \mathrm{cQSym}(R)$. -/
theorem Sym_le_cQSym (R : Type*) [CommSemiring R] : Sym R ≤ cQSym R := fun _ hf ↦
  ⟨hf.1.isCyclicQuasisymmetric, hf.2⟩
/-- `Sym R` is a subalgebra of `QSym R`. -/
theorem Sym_le_QSym (R : Type*) [CommSemiring R] : Sym R ≤ QSym R :=
  (Sym_le_cQSym R).trans (cQSym_le_QSym R)

namespace Sym
/-- Canonical `R`-algebra embedding $\mathrm{Sym}(R) \hookrightarrow \mathrm{cQSym}(R)$. -/
def toCQSym (R : Type*) [CommSemiring R] : Sym R →ₐ[R] cQSym R :=
  Subalgebra.inclusion (Sym_le_cQSym R)
theorem toCQSym_injective (R : Type*) [CommSemiring R] : Function.Injective (toCQSym R) :=
  Subalgebra.inclusion_injective (Sym_le_cQSym R)
/-- Canonical `R`-algebra embedding $\mathrm{Sym}(R) \hookrightarrow \mathrm{QSym}(R)$. -/
def toQSym (R : Type*) [CommSemiring R] : Sym R →ₐ[R] QSym R :=
  Subalgebra.inclusion (Sym_le_QSym R)
theorem toQSym_injective (R : Type*) [CommSemiring R] : Function.Injective (toQSym R) :=
  Subalgebra.inclusion_injective (Sym_le_QSym R)
section
variable {R : Type*} [CommSemiring R]
theorem isSymmetricSeries (f : Sym R) :
    MvPowerSeries.IsSymmetricSeries (f : MvPowerSeries ℕ+ R) := f.2.1
theorem isBoundedDegree (f : Sym R) :
    MvPowerSeries.IsBoundedDegree (f : MvPowerSeries ℕ+ R) := f.2.2
theorem ext_coeff {f g : Sym R} (h : ∀ u : ℕ+ →₀ ℕ, MvPowerSeries.coeff u
    (f : MvPowerSeries ℕ+ R) = MvPowerSeries.coeff u (g : MvPowerSeries ℕ+ R)) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)
@[simp] theorem coe_toCQSym (f : Sym R) :
    ((toCQSym R f : cQSym R) : MvPowerSeries ℕ+ R) = (f : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem coe_toQSym (f : Sym R) :
    ((toQSym R f : QSym R) : MvPowerSeries ℕ+ R) = (f : MvPowerSeries ℕ+ R) := by rfl
end
end Sym

/-- The `R`-submodule $\mathrm{Sym}_n(R)$ of degree-$n$ homogeneous symmetric formal power
series. -/
def SymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) : Submodule R (MvPowerSeries ℕ+ R) where
  carrier := {f : MvPowerSeries ℕ+ R | MvPowerSeries.IsSymmetricSeries f ∧ f.IsHomogeneous n}
  add_mem' ha hb := ⟨ha.1.add hb.1, MvPowerSeries.IsHomogeneous.add ha.2 hb.2⟩
  zero_mem' := ⟨MvPowerSeries.isSymmetricSeries_zero, isHomogeneous_zero n⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, isHomogeneous_smul c hf.2⟩
@[simp] theorem mem_SymHomogeneous_iff {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPowerSeries ℕ+ R} :
    f ∈ SymHomogeneous R n ↔ MvPowerSeries.IsSymmetricSeries f ∧ f.IsHomogeneous n :=
      Iff.rfl
theorem SymHomogeneous_le_cQSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    SymHomogeneous R n ≤ cQSymHomogeneous R n := fun _ hf ↦
  ⟨hf.1.isCyclicQuasisymmetric, hf.2⟩
namespace SymHomogeneous
/-- Canonical `R`-linear embedding $\mathrm{Sym}_n(R) \hookrightarrow \mathrm{Sym}(R)$. -/
def toSym (R : Type*) [CommSemiring R] (n : ℕ) : SymHomogeneous R n →ₗ[R] Sym R where
  toFun f := ⟨f.1, f.2.1, MvPowerSeries.IsHomogeneous.isBoundedDegree f.2.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Canonical `R`-linear embedding $\mathrm{Sym}_n(R) \hookrightarrow \mathrm{cQSym}_n(R)$. -/
def toCQSymHomogeneous (R : Type*) [CommSemiring R] (n : ℕ) :
    SymHomogeneous R n →ₗ[R] cQSymHomogeneous R n :=
  Submodule.inclusion (SymHomogeneous_le_cQSymHomogeneous R n)
@[simp] theorem coe_toSym {R : Type*} [CommSemiring R] {n : ℕ} (f : SymHomogeneous R n) :
    ((toSym R n f : Sym R) : MvPowerSeries ℕ+ R) = f := by rfl
@[simp] theorem coe_toCQSymHomogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    (f : SymHomogeneous R n) :
    ((toCQSymHomogeneous R n f : cQSymHomogeneous R n) : MvPowerSeries ℕ+ R) = f := by rfl
end SymHomogeneous

/-! ### 3. Monomial, Fundamental, and Orbit-Sum Cyclic Quasisymmetric Functions -/

open scoped PaperLib.Composition

private theorem sum_range_add_mod {M : Type*} [AddCommMonoid M] {s : ℕ} (hs : 0 < s)
    (f : ℕ → M) (hf : ∀ r, f (r % s) = f r) (k : ℕ) :
    (∑ r ∈ Finset.range s, f (r + k)) = ∑ r ∈ Finset.range s, f r := by
  set q := k / s; set m := k % s
  have h1 : s * q + m = k := Nat.div_add_mod k s; have h2 : m < s := Nat.mod_lt k hs
  have hdiv : ∀ r, r + k + (s - m) = r + s * (q + 1) := fun r ↦ by
    rw [← h1, Nat.mul_add, Nat.mul_one]; omega
  refine Finset.sum_nbij' (fun r ↦ (r + k) % s) (fun r ↦ (r + (s - m)) % s)
    (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hs))
    (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hs))
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [Nat.mod_add_mod, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [Nat.mod_add_mod, show r + (s - m) + k = r + k + (s - m) by omega, hdiv,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]) (fun r _ ↦ (hf (r + k)).symm)

private theorem list_rotate_cancel_right {α : Type*} {l₁ l₂ : List α} {s q : ℕ}
    (hs : 0 < s) (hl : l₁.length = s) (h : l₁.rotate q = l₂) : l₂.rotate (s - q % s) = l₁ := by
  set t := q / s; set m := q % s
  have h1 : s * t + m = q := Nat.div_add_mod q s; have h2 : m < s := Nat.mod_lt q hs
  have hdiv : q + (s - m) = s * (t + 1) := by rw [← h1, Nat.mul_add, Nat.mul_one]; omega
  rw [← h, List.rotate_rotate, ← List.rotate_mod, hl, hdiv, Nat.mul_mod_right, List.rotate_zero]

private theorem list_rotate_right_inj {α : Type*} {l₁ l₂ : List α} {s q : ℕ}
    (hs : 0 < s) (h₁ : l₁.length = s) (h₂ : l₂.length = s) (h : l₁.rotate q = l₂.rotate q) :
    l₁ = l₂ :=
  (list_rotate_cancel_right (q := q) hs h₁ rfl).symm.trans (list_rotate_cancel_right hs h₂ h.symm)

private def cyclicMonomialSeries (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    MvPowerSeries ℕ+ R :=
  if 0 < n then
    ∑ r ∈ Finset.range α.length, (monomialQSym R (Composition.rotate α r) : MvPowerSeries ℕ+ R)
  else 1

private theorem isCyclicQuasisymmetric_cyclicMonomialSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : MvPowerSeries.IsCyclicQuasisymmetric (cyclicMonomialSeries R α) := by
  by_cases hn : 0 < n
  · refine MvPowerSeries.isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ ?_
    rcases huv with ⟨q, hq⟩; have hs : 0 < α.length := α.length_pos_of_pos hn
    simp only [cyclicMonomialSeries, hn, ↓reduceIte, map_sum, coeff_monomialQSym,
      Composition.rotate_blocks]
    by_cases hlen : (suppVals u).length = α.length
    · have hiff : ∀ r, (suppVals u = α.blocks.rotate r) ↔
          (suppVals v = α.blocks.rotate (r + q)) := fun r ↦
        ⟨fun hr ↦ by rw [← hq, hr, List.rotate_rotate], fun hr ↦
          list_rotate_right_inj hs hlen (by simp) (by rw [hq, hr, List.rotate_rotate])⟩
      simp_rw [hiff]
      exact sum_range_add_mod hs (fun r ↦ if suppVals v = α.blocks.rotate r then (1 : R) else 0)
        (fun r ↦ by simp [List.rotate_mod]) q
    · have hlen_v : (suppVals v).length ≠ α.length := by
        simpa [← hq, List.length_rotate] using hlen
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> exact fun r _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by simpa [α.blocks_length] using congrArg List.length h) (by assumption)
  · obtain rfl : n = 0 := by omega
    simpa [cyclicMonomialSeries] using MvPowerSeries.isCyclicQuasisymmetric_one (R := R)

private theorem isHomogeneous_cyclicMonomialSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : (cyclicMonomialSeries R α).IsHomogeneous n := by
  by_cases hn : 0 < n
  · simp only [cyclicMonomialSeries, hn, ↓reduceIte]
    exact isHomogeneous_sum _ _ fun r _ ↦
      (mem_QSymHomogeneous_iff.mp (monomialQSym_mem_homogeneous R (Composition.rotate α r))).2
  · obtain rfl : n = 0 := by omega
    simpa [cyclicMonomialSeries] using isHomogeneous_one (σ := ℕ+) (R := R)

/-- Monomial cyclic quasisymmetric function $M^{\mathrm{cyc}}_\alpha \in \mathrm{cQSym}(R)$
defined as $\sum_{r = 0}^{\ell(\alpha) - 1} M_{\mathrm{rot}_r(\alpha)}$ for $n \ge 1$ and $1$
for $n = 0$. -/
def cyclicMonomialQSym (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) : cQSym R :=
  ⟨cyclicMonomialSeries R α, isCyclicQuasisymmetric_cyclicMonomialSeries R α,
    MvPowerSeries.IsHomogeneous.isBoundedDegree (isHomogeneous_cyclicMonomialSeries R α)⟩
@[simp] theorem cyclicMonomialQSym_zero (R : Type*) [CommSemiring R] (α : Composition 0) :
    cyclicMonomialQSym R α = 1 := by
  apply cQSym.ext_coeff; intro u; change MvPowerSeries.coeff u (cyclicMonomialSeries R α) = _
  simp [cyclicMonomialSeries]
theorem toQSym_cyclicMonomialQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) : cQSym.toQSym R (cyclicMonomialQSym R α) =
      ∑ r ∈ Finset.range α.length, monomialQSym R (Composition.rotate α r) := by
  apply QSym.ext_coeff; intro u; rw [cQSym.coe_toQSym]
  change MvPowerSeries.coeff u (cyclicMonomialSeries R α) = MvPowerSeries.coeff u
    ((QSym R).val (∑ r ∈ Finset.range α.length, monomialQSym R (Composition.rotate α r)))
  rw [map_sum, map_sum]; simp [cyclicMonomialSeries, hn]
theorem coe_cyclicMonomialQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) : (cyclicMonomialQSym R α : MvPowerSeries ℕ+ R) =
      ∑ r ∈ Finset.range α.length,
        (monomialQSym R (Composition.rotate α r) : MvPowerSeries ℕ+ R) := by
  change cyclicMonomialSeries R α = _; simp [cyclicMonomialSeries, hn]
theorem coeff_cyclicMonomialQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) (u : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff u (cyclicMonomialQSym R α : MvPowerSeries ℕ+ R) =
      ∑ r ∈ Finset.range α.length,
        if suppVals u = (Composition.rotate α r).blocks then 1 else 0 := by
  rw [coe_cyclicMonomialQSym_pos R hn α, map_sum]; simp [coeff_monomialQSym]
theorem cyclicMonomialQSym_mem_homogeneous (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : (cyclicMonomialQSym R α : MvPowerSeries ℕ+ R) ∈ cQSymHomogeneous R n :=
  ⟨isCyclicQuasisymmetric_cyclicMonomialSeries R α, isHomogeneous_cyclicMonomialSeries R α⟩
/-- `cyclicMonomialQSym R α` viewed in `cQSymHomogeneous R n`. -/
def cyclicMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    cQSymHomogeneous R n :=
  ⟨cyclicMonomialQSym R α, cyclicMonomialQSym_mem_homogeneous R α⟩
@[simp] theorem coe_cyclicMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) : (cyclicMonomialQSymHom R α : MvPowerSeries ℕ+ R) =
      (cyclicMonomialQSym R α : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem toCQSym_cyclicMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) :
    cQSymHomogeneous.toCQSym R n (cyclicMonomialQSymHom R α) = cyclicMonomialQSym R α := by rfl

/-- Cyclic-rotation invariance of $M^{\mathrm{cyc}}_\alpha$. -/
@[simp] theorem cyclicMonomialQSym_rotate (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) (q : ℕ) :
    cyclicMonomialQSym R (Composition.rotate α q) = cyclicMonomialQSym R α := by
  by_cases hn : 0 < n
  · apply cQSym.toQSym_injective R
    rw [toQSym_cyclicMonomialQSym_pos R hn, toQSym_cyclicMonomialQSym_pos R hn,
      Composition.rotate_length]
    simp_rw [Composition.rotate_rotate, Nat.add_comm q _]
    exact sum_range_add_mod (α.length_pos_of_pos hn)
      (fun r ↦ monomialQSym R (Composition.rotate α r)) (fun r ↦ by rw [Composition.rotate_mod]) q
  · obtain rfl : n = 0 := by omega
    simp
@[simp] theorem cyclicMonomialQSymHom_rotate (R : Type*) [CommSemiring R] {n : ℕ}
    (α : Composition n) (q : ℕ) :
    cyclicMonomialQSymHom R (Composition.rotate α q) = cyclicMonomialQSymHom R α :=
  cQSymHomogeneous.toCQSym_injective n (cyclicMonomialQSym_rotate R α q)
theorem cyclicMonomialQSym_eq_of_isCyclicShift (R : Type*) [CommSemiring R] {n : ℕ}
    {α β : Composition n} (h : Composition.IsCyclicShift α β) :
    cyclicMonomialQSym R α = cyclicMonomialQSym R β := by
  rcases Composition.isCyclicShift_iff.mp h with ⟨k, rfl⟩
  exact (cyclicMonomialQSym_rotate R α k).symm

/-- Subset-indexed monomial cyclic quasisymmetric function $M^{\mathrm{cyc}}_{n, E} \in
\mathrm{cQSym}(R)$, equal to $M^{\mathrm{cyc}}_{\psi(E \cap [n])}$ when $n \ge 1$ and $E \cap
[n] \neq \emptyset$, and $0$ otherwise. -/
def cyclicMonomialSubsetQSym (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) : cQSym R :=
  if 0 < n then if hE : (E ∩ Finset.Icc 1 n).Nonempty then cyclicMonomialQSym R
    (nonemptySubsetToComp ⟨E ∩ Finset.Icc 1 n, Finset.inter_subset_right, hE⟩) else 0 else 0
theorem cyclicMonomialSubsetQSym_def (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    cyclicMonomialSubsetQSym R n E = if 0 < n then
      if hE : (E ∩ Finset.Icc 1 n).Nonempty then cyclicMonomialQSym R
        (nonemptySubsetToComp ⟨E ∩ Finset.Icc 1 n, Finset.inter_subset_right, hE⟩)
      else 0 else 0 := by rfl
@[simp] theorem cyclicMonomialSubsetQSym_zero (R : Type*) [CommSemiring R] (E : Finset ℕ) :
    cyclicMonomialSubsetQSym R 0 E = 0 := by simp [cyclicMonomialSubsetQSym_def]
@[simp] theorem cyclicMonomialSubsetQSym_empty (R : Type*) [CommSemiring R] (n : ℕ) :
    cyclicMonomialSubsetQSym R n ∅ = 0 := by simp [cyclicMonomialSubsetQSym_def]
@[simp] theorem cyclicMonomialSubsetQSym_inter_Icc (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) :
    cyclicMonomialSubsetQSym R n (E ∩ Finset.Icc 1 n) = cyclicMonomialSubsetQSym R n E := by
  simp only [cyclicMonomialSubsetQSym_def, Finset.inter_assoc, Finset.inter_self]
theorem cyclicMonomialSubsetQSym_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) (hne : E.Nonempty) :
    cyclicMonomialSubsetQSym R n E =
      cyclicMonomialQSym R (nonemptySubsetToComp ⟨E, hE, hne⟩) := by
  have hE' : (E ∩ Finset.Icc 1 n).Nonempty := by rwa [Finset.inter_eq_left.mpr hE]
  simp only [cyclicMonomialSubsetQSym_def, hn, ↓reduceIte, hE', ↓reduceDIte]
  congr 2; exact Subtype.ext (Finset.inter_eq_left.mpr hE)
theorem cyclicMonomialSubsetQSym_mem_homogeneous (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) :
    (cyclicMonomialSubsetQSym R n E : MvPowerSeries ℕ+ R) ∈ cQSymHomogeneous R n := by
  rw [cyclicMonomialSubsetQSym_def]; split_ifs
  · exact cyclicMonomialQSym_mem_homogeneous R _
  · exact ⟨MvPowerSeries.isCyclicQuasisymmetric_zero, isHomogeneous_zero n⟩
  · exact ⟨MvPowerSeries.isCyclicQuasisymmetric_zero, isHomogeneous_zero n⟩
/-- `cyclicMonomialSubsetQSym R n E` viewed in `cQSymHomogeneous R n`. -/
def cyclicMonomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    cQSymHomogeneous R n :=
  ⟨cyclicMonomialSubsetQSym R n E, cyclicMonomialSubsetQSym_mem_homogeneous R n E⟩
@[simp] theorem coe_cyclicMonomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) : (cyclicMonomialSubsetQSymHom R n E : MvPowerSeries ℕ+ R) =
      (cyclicMonomialSubsetQSym R n E : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem toCQSym_cyclicMonomialSubsetQSymHom (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) : cQSymHomogeneous.toCQSym R n (cyclicMonomialSubsetQSymHom R n E) =
      cyclicMonomialSubsetQSym R n E := by rfl

/-- Cyclic-shift invariance of $M^{\mathrm{cyc}}_{n, E}$ for $E \subseteq [n]$. -/
@[simp] theorem cyclicMonomialSubsetQSym_cyclicShiftIcc (R : Type*) [CommSemiring R] {n : ℕ}
    (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    cyclicMonomialSubsetQSym R n (Finset.cyclicShiftIcc n i E) =
      cyclicMonomialSubsetQSym R n E := by
  by_cases hn : 0 < n
  · by_cases hne : E.Nonempty
    · have hne' : (Finset.cyclicShiftIcc n i E).Nonempty := Finset.cyclicShiftIcc_nonempty.mpr hne
      have hsub' : Finset.cyclicShiftIcc n i E ⊆ Finset.Icc 1 n :=
        Finset.cyclicShiftIcc_subset_Icc hn i E
      rw [cyclicMonomialSubsetQSym_pos R hn hsub' hne', cyclicMonomialSubsetQSym_pos R hn hE hne]
      exact (cyclicMonomialQSym_eq_of_isCyclicShift R
        (isCyclicShift_nonemptySubsetToComp hn (E₁ := ⟨E, hE, hne⟩)
          (E₂ := ⟨Finset.cyclicShiftIcc n i E, hsub', hne'⟩)
          ((isCyclicShiftSubset_def _ _).mpr ⟨i, rfl⟩))).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp
  · obtain rfl : n = 0 := by omega
    simp
@[simp] theorem cyclicMonomialSubsetQSymHom_cyclicShiftIcc (R : Type*) [CommSemiring R] {n : ℕ}
    (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    cyclicMonomialSubsetQSymHom R n (Finset.cyclicShiftIcc n i E) =
      cyclicMonomialSubsetQSymHom R n E :=
  cQSymHomogeneous.toCQSym_injective n (cyclicMonomialSubsetQSym_cyclicShiftIcc R i hE)

/-- **Adin--Gessel--Reiner--Roichman Lemma 2.5**: for $n \ge 1$ and $E \subseteq [n]$,
$M^{\mathrm{cyc}}_{n, E} = \sum_{e \in E} M_{n, (E - e) \cap [n - 1]}$ inside $\mathrm{QSym}(R)$. -/
theorem toQSym_cyclicMonomialSubsetQSym (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    cQSym.toQSym R (cyclicMonomialSubsetQSym R n E) =
      ∑ e ∈ E, monomialSubsetQSym R n (Finset.cyclicShiftIcc n (-(e : ℤ)) E) := by
  by_cases hne : E.Nonempty
  · let E' : NonemptySubsetIcc n := ⟨E, hE, hne⟩
    rw [cyclicMonomialSubsetQSym_pos R hn hE hne, toQSym_cyclicMonomialQSym_pos R hn,
      length_nonemptySubsetToComp E']
    have himg := congrArg (fun m ↦ (m.map (monomialQSym R)).sum)
      (image_subsetToComp_cyclicShiftIcc_neg hn E')
    simp only [Multiset.map_map, Function.comp_def] at himg
    change (E.val.map fun e : ℕ ↦ monomialQSym R
      (subsetToComp n (Finset.cyclicShiftIcc n (-(e : ℤ)) E))).sum =
      ((Finset.range E.card).val.map fun r ↦
        monomialQSym R (Composition.rotate (nonemptySubsetToComp E') r)).sum at himg
    simp only [Finset.sum_map_val, ← monomialSubsetQSym_pos R hn] at himg; exact himg.symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp

/-- Fundamental cyclic quasisymmetric function $F^{\mathrm{cyc}}_{n, E} :=
\sum_{(E \cap [n]) \subseteq L \subseteq [n]} M^{\mathrm{cyc}}_{n, L} \in \mathrm{cQSym}(R)$. -/
def cyclicFundamentalQSym (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) : cQSym R :=
  ∑ L ∈ (Finset.Icc 1 n).powerset with E ∩ Finset.Icc 1 n ⊆ L, cyclicMonomialSubsetQSym R n L
theorem cyclicFundamentalQSym_def (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    cyclicFundamentalQSym R n E = ∑ L ∈ (Finset.Icc 1 n).powerset with
      E ∩ Finset.Icc 1 n ⊆ L, cyclicMonomialSubsetQSym R n L := by rfl
@[simp] theorem cyclicFundamentalQSym_inter_Icc (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) :
    cyclicFundamentalQSym R n (E ∩ Finset.Icc 1 n) = cyclicFundamentalQSym R n E := by
  simp only [cyclicFundamentalQSym_def, Finset.inter_assoc, Finset.inter_self]
theorem cyclicFundamentalQSym_eq_sum (R : Type*) [CommSemiring R] {n : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) : cyclicFundamentalQSym R n E =
      ∑ L ∈ (Finset.Icc 1 n).powerset with E ⊆ L, cyclicMonomialSubsetQSym R n L := by
  rw [cyclicFundamentalQSym_def, Finset.inter_eq_left.mpr hE]
@[simp] theorem cyclicFundamentalQSym_zero (R : Type*) [CommSemiring R] (E : Finset ℕ) :
    cyclicFundamentalQSym R 0 E = 0 := by simp [cyclicFundamentalQSym_def]
theorem cyclicFundamentalQSym_mem_homogeneous (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R) ∈ cQSymHomogeneous R n := by
  rw [cyclicFundamentalQSym_def]; change ((cQSym R).val _) ∈ cQSymHomogeneous R n; rw [map_sum]
  exact Submodule.sum_mem _ fun L _ ↦ cyclicMonomialSubsetQSym_mem_homogeneous R n L
/-- `cyclicFundamentalQSym R n E` viewed in `cQSymHomogeneous R n`. -/
def cyclicFundamentalQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    cQSymHomogeneous R n :=
  ⟨cyclicFundamentalQSym R n E, cyclicFundamentalQSym_mem_homogeneous R n E⟩
@[simp] theorem coe_cyclicFundamentalQSymHom (R : Type*) [CommSemiring R] (n : ℕ) (E : Finset ℕ) :
    (cyclicFundamentalQSymHom R n E : MvPowerSeries ℕ+ R) =
      (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem toCQSym_cyclicFundamentalQSymHom (R : Type*) [CommSemiring R] (n : ℕ)
    (E : Finset ℕ) : cQSymHomogeneous.toCQSym R n (cyclicFundamentalQSymHom R n E) =
      cyclicFundamentalQSym R n E := by rfl

/-- Cyclic-shift invariance of $F^{\mathrm{cyc}}_{n, E}$ for $E \subseteq [n]$. -/
@[simp] theorem cyclicFundamentalQSym_cyclicShiftIcc (R : Type*) [CommSemiring R] {n : ℕ} (i : ℤ)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    cyclicFundamentalQSym R n (Finset.cyclicShiftIcc n i E) = cyclicFundamentalQSym R n E := by
  by_cases hn : 0 < n
  · rw [cyclicFundamentalQSym_eq_sum R (Finset.cyclicShiftIcc_subset_Icc hn i E),
      cyclicFundamentalQSym_eq_sum R hE]
    refine Finset.sum_nbij' (Finset.cyclicShiftIcc n (-i)) (Finset.cyclicShiftIcc n i)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.cyclicShiftIcc_subset_Icc hn (-i) L), by
          rw [← Finset.cyclicShiftIcc_neg_cancel_left i hE,
            Finset.cyclicShiftIcc_def n (-i), Finset.cyclicShiftIcc_def n (-i)]
          exact Finset.image_subset_image (Finset.mem_filter.mp hL).2⟩)
      (fun L hL ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.cyclicShiftIcc_subset_Icc hn i L), by
          simp only [Finset.cyclicShiftIcc_def]
          exact Finset.image_subset_image (Finset.mem_filter.mp hL).2⟩)
      (fun L hL ↦ Finset.cyclicShiftIcc_neg_cancel_right i
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1))
      (fun L hL ↦ Finset.cyclicShiftIcc_neg_cancel_left i
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1))
      (fun L hL ↦ (cyclicMonomialSubsetQSym_cyclicShiftIcc R (-i)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1)).symm)
  · obtain rfl : n = 0 := by omega
    simp
@[simp] theorem cyclicFundamentalQSymHom_cyclicShiftIcc (R : Type*) [CommSemiring R] {n : ℕ}
    (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    cyclicFundamentalQSymHom R n (Finset.cyclicShiftIcc n i E) = cyclicFundamentalQSymHom R n E :=
  cQSymHomogeneous.toCQSym_injective n (cyclicFundamentalQSym_cyclicShiftIcc R i hE)

/-- **Adin--Gessel--Reiner--Roichman Proposition 2.15**: for $n \ge 1$ and $E \subseteq [n]$,
$F^{\mathrm{cyc}}_{n, E} = \sum_{i \in [n]} F_{n, (E - i) \cap [n - 1]}$ inside $\mathrm{QSym}(R)$.
-/
theorem toQSym_cyclicFundamentalQSym (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) : cQSym.toQSym R (cyclicFundamentalQSym R n E) =
      ∑ i ∈ Finset.Icc 1 n, fundamentalSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) E) := by
  rw [cyclicFundamentalQSym_eq_sum R hE, map_sum]
  have hinner : ∀ L ∈ (Finset.Icc 1 n).powerset.filter (E ⊆ ·),
      cQSym.toQSym R (cyclicMonomialSubsetQSym R n L) = ∑ i ∈ Finset.Icc 1 n, if i ∈ L then
        monomialSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) L) else 0 := fun L hL ↦ by
    have hLsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
    rw [toQSym_cyclicMonomialSubsetQSym R hn hLsub, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; exact
      ⟨fun hx ↦ ⟨hLsub hx, hx⟩, fun hx ↦ hx.2⟩) fun _ _ ↦ rfl
  have hpush : ∀ a, (if E ⊆ a then ∑ i ∈ Finset.Icc 1 n, if i ∈ a then
      monomialSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) a) else 0 else 0) =
      ∑ i ∈ Finset.Icc 1 n, if E ∪ {i} ⊆ a then
        monomialSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) a) else 0 := fun a ↦ by
    by_cases hEa : E ⊆ a
    · simp only [hEa, ↓reduceIte, Finset.union_subset_iff, Finset.singleton_subset_iff, true_and]
    · simp only [hEa, ↓reduceIte, Finset.union_subset_iff, Finset.singleton_subset_iff, false_and]
      exact (Finset.sum_eq_zero fun _ _ ↦ rfl).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_filter]; simp_rw [hpush]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [← Finset.sum_filter]
  have hbij : (∑ L ∈ (Finset.Icc 1 n).powerset with E ∪ {i} ⊆ L,
        monomialSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) L)) =
      ∑ K ∈ (Finset.Icc 1 (n - 1)).powerset with
        (Finset.cyclicShiftIcc n (-(i : ℤ)) E ∩ Finset.Icc 1 (n - 1)) ⊆ K,
          monomialSubsetQSym R n K := Finset.sum_nbij'
    (fun L ↦ Finset.cyclicShiftIcc n (-(i : ℤ)) L ∩ Finset.Icc 1 (n - 1))
    (fun K ↦ Finset.cyclicShiftIcc n (i : ℤ) (K ∪ {n}))
    (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.inter_subset_inter_right (by
        simp only [Finset.cyclicShiftIcc_def]
        exact Finset.image_subset_image
          (Finset.subset_union_left.trans (Finset.mem_filter.mp hL).2))⟩)
    (fun K hK ↦ by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.cyclicShiftIcc_subset_Icc hn i _), Finset.union_subset ?_
          (Finset.singleton_subset_iff.mpr (by
            rw [Finset.cyclicShiftIcc_def]
            exact Finset.mem_image.mpr ⟨n, Finset.mem_union_right _ (Finset.mem_singleton_self n),
              by
                have h0 := Nat.cyclicShiftMod_neg_cancel_right i hi
                rwa [Nat.cyclicShiftMod_neg_self hn i] at h0⟩))⟩
      have hEsub : Finset.cyclicShiftIcc n (-(i : ℤ)) E ⊆ K ∪ {n} := fun x hx ↦ by
        have hxI := Finset.mem_Icc.mp (Finset.cyclicShiftIcc_subset_Icc hn (-(i : ℤ)) E hx)
        by_cases hxn : x = n
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxn)
        · exact Finset.mem_union_left _
            ((Finset.mem_filter.mp hK).2 (Finset.mem_inter.mpr ⟨hx, by simp [hxI.1]; omega⟩))
      simpa only [← Finset.cyclicShiftIcc_def, Finset.cyclicShiftIcc_neg_cancel_right i hE]
        using Finset.image_subset_image (f := Nat.cyclicShiftMod n (i : ℤ)) hEsub)
    (fun L hL ↦ by
      have hL' := Finset.mem_filter.mp hL
      have hn_mem : n ∈ Finset.cyclicShiftIcc n (-(i : ℤ)) L := by
        rw [Finset.cyclicShiftIcc_def]
        exact Finset.mem_image.mpr ⟨i, hL'.2 (by simp), Nat.cyclicShiftMod_neg_self hn i⟩
      have hunion : (Finset.cyclicShiftIcc n (-(i : ℤ)) L ∩ Finset.Icc 1 (n - 1)) ∪ {n} =
          Finset.cyclicShiftIcc n (-(i : ℤ)) L := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨fun hx ↦ hx.elim (fun h ↦ h.1) (· ▸ hn_mem), fun hx ↦ ?_⟩
        have hxI := Finset.mem_Icc.mp (Finset.cyclicShiftIcc_subset_Icc hn (-(i : ℤ)) L hx)
        exact (eq_or_ne x n).elim Or.inr fun _ ↦ Or.inl ⟨hx, hxI.1, by omega⟩
      rw [hunion, Finset.cyclicShiftIcc_neg_cancel_right i (Finset.mem_powerset.mp hL'.1)])
    (fun K hK ↦ by
      have hKsub : K ⊆ Finset.Icc 1 (n - 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
      rw [Finset.cyclicShiftIcc_neg_cancel_left i (Finset.union_subset
        (hKsub.trans (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)))
        (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)))]
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      exact ⟨fun ⟨hx, _, _⟩ ↦ hx.elim id fun rfl ↦ by omega,
        fun hx ↦ ⟨Or.inl hx, Finset.mem_Icc.mp (hKsub hx)⟩⟩)
    fun _ _ ↦ (monomialSubsetQSym_inter_Icc R n _).symm
  rw [hbij, ← fundamentalSubsetQSym_eq_sum_monomialSubsetQSym R hn Finset.inter_subset_right,
    fundamentalSubsetQSym_inter_Icc]

/-- Inclusion--exclusion on the Boolean lattice $2^{[n]}$: for $E \subseteq [n]$ over a
commutative ring $R$, $M^{\mathrm{cyc}}_{n, E} = \sum_{E \subseteq L \subseteq [n]}
(-1)^{|L \setminus E|} F^{\mathrm{cyc}}_{n, L}$. -/
theorem cyclicMonomialSubsetQSym_eq_sum_cyclicFundamentalQSym (R : Type*) [CommRing R] (n : ℕ)
    {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) : cyclicMonomialSubsetQSym R n E =
      ∑ L ∈ (Finset.Icc 1 n).powerset with E ⊆ L,
        ((-1 : ℤ) ^ (L \ E).card) • cyclicFundamentalQSym R n L := by
  set U := Finset.Icc 1 n
  have hsub : ∀ L ∈ U.powerset.filter (E ⊆ ·), ((-1 : ℤ) ^ (L \ E).card) •
        cyclicFundamentalQSym R n L = ∑ K ∈ U.powerset with L ⊆ K,
          ((-1 : ℤ) ^ (L \ E).card) • cyclicMonomialSubsetQSym R n K := fun L hL ↦ by
    rw [cyclicFundamentalQSym_eq_sum R (Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1)]
    simp only [zsmul_eq_mul, Finset.mul_sum]
    rfl
  have hswap : (∑ L ∈ U.powerset with E ⊆ L, ∑ K ∈ U.powerset with L ⊆ K,
        ((-1 : ℤ) ^ (L \ E).card) • cyclicMonomialSubsetQSym R n K) =
      ∑ K ∈ U.powerset with E ⊆ K,
        (∑ L ∈ U.powerset with E ⊆ L ∧ L ⊆ K, (-1 : ℤ) ^ (L \ E).card) •
          cyclicMonomialSubsetQSym R n K := by
    have hpush : ∀ L, (if E ⊆ L then ∑ K ∈ U.powerset, if L ⊆ K then
          ((-1 : ℤ) ^ (L \ E).card) • cyclicMonomialSubsetQSym R n K else 0 else 0) =
        ∑ K ∈ U.powerset, if E ⊆ L ∧ L ⊆ K then
          ((-1 : ℤ) ^ (L \ E).card) • cyclicMonomialSubsetQSym R n K else 0 :=
      fun L ↦ by by_cases hEL : E ⊆ L <;> simp [hEL]
    simp only [Finset.sum_filter, hpush]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl
      fun K _ ↦ by
      by_cases hEK : E ⊆ K
      · simp only [hEK, ↓reduceIte, zsmul_eq_mul, Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        split_ifs <;> simp
      · simp only [hEK, ↓reduceIte]
        exact Finset.sum_eq_zero fun L _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hEK
  have hinner : ∀ K ∈ U.powerset.filter (E ⊆ ·), (∑ L ∈ U.powerset with E ⊆ L ∧ L ⊆ K,
        (-1 : ℤ) ^ (L \ E).card) = if K = E then 1 else 0 := fun K hK ↦ by
    have hK' := Finset.mem_filter.mp hK; have hKU : K ⊆ U := Finset.mem_powerset.mp hK'.1
    have hbij : (∑ L ∈ U.powerset with E ⊆ L ∧ L ⊆ K, (-1 : ℤ) ^ (L \ E).card) =
        ∑ S ∈ (K \ E).powerset, (-1 : ℤ) ^ S.card := Finset.sum_nbij' (· \ E) (E ∪ ·)
      (fun _ hL ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hL).2.2 le_rfl))
      (fun _ hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hE
        ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset |>.trans hKU)),
        Finset.subset_union_left,
        Finset.union_subset hK'.2 ((Finset.mem_powerset.mp hS).trans Finset.sdiff_subset)⟩)
      (fun _ hL ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2.1)
      (fun _ hS ↦ Finset.union_sdiff_cancel_left
        (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hS))) fun _ _ ↦ rfl
    rw [hbij, Finset.sum_powerset_neg_one_pow_card]; simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases hKE : K = E
    · simp [hKE]
    · simp [hKE, show ¬ K ⊆ E from fun h ↦ hKE (le_antisymm h hK'.2)]
  rw [Finset.sum_congr rfl hsub, hswap, Eq.comm, Finset.sum_congr rfl fun K hK ↦ by
      rw [hinner K hK], Finset.sum_eq_single E (fun K _ hKE ↦ by simp [hKE])
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, le_rfl⟩) hnot)]
  simp

/-- Alternating sum $\sum_{L \subseteq [n]} (-1)^{|L|} F^{\mathrm{cyc}}_{n, L} = 0$. -/
theorem sum_cyclicFundamentalQSym_alternating_eq_zero (R : Type*) [CommRing R] (n : ℕ) :
    (∑ L ∈ (Finset.Icc 1 n).powerset, ((-1 : ℤ) ^ L.card) • cyclicFundamentalQSym R n L) = 0 := by
  have h := cyclicMonomialSubsetQSym_eq_sum_cyclicFundamentalQSym R n (Finset.empty_subset _)
  simp only [cyclicMonomialSubsetQSym_empty, Finset.empty_subset, Finset.filter_true,
    Finset.sdiff_empty] at h; exact h.symm

/-- Linear relation $F^{\mathrm{cyc}}_{n, \emptyset} = \sum_{\emptyset \neq L \subseteq [n]}
(-1)^{|L| - 1} F^{\mathrm{cyc}}_{n, L}$. -/
theorem cyclicFundamentalQSym_empty_eq_sum_nonempty (R : Type*) [CommRing R] (n : ℕ) :
    cyclicFundamentalQSym R n ∅ = ∑ L ∈ (Finset.Icc 1 n).powerset with L.Nonempty,
      ((-1 : ℤ) ^ (L.card - 1)) • cyclicFundamentalQSym R n L := by
  have h0 := sum_cyclicFundamentalQSym_alternating_eq_zero R n
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.Icc 1 n)),
    Finset.card_empty, pow_zero, one_zsmul, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at h0
  rw [h0, show (Finset.Icc 1 n).powerset.erase ∅ =
      (Finset.Icc 1 n).powerset.filter Finset.Nonempty from by
    ext L; simp [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty, and_comm]]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr (Finset.mem_filter.mp hL).2
  rw [show (-1 : ℤ) ^ L.card = -((-1 : ℤ) ^ (L.card - 1)) from by
    conv_lhs => rw [show L.card = (L.card - 1) + 1 by omega]; rw [pow_succ, mul_neg_one],
    neg_zsmul, neg_neg]

private def cyclicOrbitSeries (R : Type*) [CommSemiring R] {n : ℕ} (C : CyclicComposition n) :
    MvPowerSeries ℕ+ R :=
  fun u ↦ if hdeg : u.degree = n then
    if (⟦⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk,
      (sum_suppVals u).trans hdeg⟩⟧ : CyclicComposition n) = C then 1 else 0 else 0

private theorem isCyclicQuasisymmetric_cyclicOrbitSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) : MvPowerSeries.IsCyclicQuasisymmetric (cyclicOrbitSeries R C) := by
  refine MvPowerSeries.isCyclicQuasisymmetric_iff_suppVals.mpr fun u v huv ↦ ?_
  have hdeg_uv : u.degree = v.degree := by
    rw [← sum_suppVals u, ← sum_suppVals v, huv.perm.sum_eq]
  change (cyclicOrbitSeries R C) u = (cyclicOrbitSeries R C) v; dsimp only [cyclicOrbitSeries]
  by_cases hdeg : u.degree = n
  · let α : Composition n :=
      ⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk, (sum_suppVals u).trans hdeg⟩
    let β : Composition n :=
      ⟨suppVals v, fun hk ↦ pos_of_mem_suppVals hk, (sum_suppVals v).trans (hdeg_uv ▸ hdeg)⟩
    have hquot : (⟦α⟧ : CyclicComposition n) = ⟦β⟧ :=
      Quotient.sound ((Composition.cyclicShiftSetoid_rel α β).mpr (by
        rw [Composition.isCyclicShift_def]; exact huv))
    simp only [hdeg, hdeg_uv ▸ hdeg, ↓reduceDIte]
    change (if (⟦α⟧ : CyclicComposition n) = C then (1 : R) else 0) =
      if (⟦β⟧ : CyclicComposition n) = C then 1 else 0
    rw [hquot]
  · simp only [hdeg, hdeg_uv ▸ hdeg, ↓reduceDIte]

private theorem isHomogeneous_cyclicOrbitSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) : (cyclicOrbitSeries R C).IsHomogeneous n := fun {u} hu ↦ by
  change (cyclicOrbitSeries R C) u ≠ 0 at hu; dsimp only [cyclicOrbitSeries] at hu
  split_ifs at hu with hdeg
  · simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]; exact hdeg
  · exact absurd rfl hu
  · exact absurd rfl hu

/-- Multiplicity-free orbit-sum cyclic monomial function
$\widetilde{M}^{\mathrm{cyc}}_C := \sum_{\beta \in C} M_\beta \in \mathrm{cQSym}(R)$. -/
def cyclicOrbitMonomialQSym (R : Type*) [CommSemiring R] {n : ℕ} (C : CyclicComposition n) :
    cQSym R :=
  ⟨cyclicOrbitSeries R C, isCyclicQuasisymmetric_cyclicOrbitSeries R C,
    MvPowerSeries.IsHomogeneous.isBoundedDegree (isHomogeneous_cyclicOrbitSeries R C)⟩
theorem coeff_cyclicOrbitMonomialQSym (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) (u : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff u (cyclicOrbitMonomialQSym R C : MvPowerSeries ℕ+ R) =
      if hdeg : u.degree = n then
        if (⟦⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk,
          (sum_suppVals u).trans hdeg⟩⟧ : CyclicComposition n) = C then 1 else 0 else 0 := by rfl
@[simp] theorem coeff_cyclicOrbitMonomialQSym_canonicalFinsupp (R : Type*) [CommSemiring R]
    {n : ℕ} (C : CyclicComposition n) (α : Composition n) :
    MvPowerSeries.coeff (canonicalFinsupp α) (cyclicOrbitMonomialQSym R C : MvPowerSeries ℕ+ R) =
      if (⟦α⟧ : CyclicComposition n) = C then 1 else 0 := by
  have hdeg : (canonicalFinsupp α).degree = n := degree_canonicalFinsupp α
  have heq : (⟨suppVals (canonicalFinsupp α), fun hk ↦ pos_of_mem_suppVals hk,
      (sum_suppVals (canonicalFinsupp α)).trans hdeg⟩ : Composition n) = α :=
    Composition.ext_iff.mpr (suppVals_canonicalFinsupp α)
  simp only [coeff_cyclicOrbitMonomialQSym, hdeg, ↓reduceDIte, heq]

/-- Expansion $\widetilde{M}^{\mathrm{cyc}}_C = \sum_{\beta \in C} M_\beta$ in $\mathrm{QSym}(R)$.
-/
theorem toQSym_cyclicOrbitMonomialQSym (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) : cQSym.toQSym R (cyclicOrbitMonomialQSym R C) =
      ∑ β : Composition n with (⟦β⟧ : CyclicComposition n) = C, monomialQSym R β := by
  apply QSym.ext_coeff; intro u; rw [cQSym.coe_toQSym]
  change MvPowerSeries.coeff u (cyclicOrbitMonomialQSym R C : MvPowerSeries ℕ+ R) =
    MvPowerSeries.coeff u ((QSym R).val
      (∑ β : Composition n with (⟦β⟧ : CyclicComposition n) = C, monomialQSym R β))
  rw [map_sum, map_sum, coeff_cyclicOrbitMonomialQSym, Finset.sum_congr rfl fun β _ ↦
    show MvPowerSeries.coeff u ((QSym R).val (monomialQSym R β)) =
      if suppVals u = β.blocks then 1 else 0 from coeff_monomialQSym R β u]
  by_cases hdeg : u.degree = n
  · simp only [hdeg, ↓reduceDIte]
    let α : Composition n :=
      ⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk, (sum_suppVals u).trans hdeg⟩
    have hsum : (∑ β ∈ Finset.univ.filter fun β : Composition n ↦ (⟦β⟧ : CyclicComposition n) = C,
        if suppVals u = β.blocks then (1 : R) else 0) =
        if (⟦α⟧ : CyclicComposition n) = C then 1 else 0 := by
      have hcongr : ∀ β : Composition n, (if suppVals u = β.blocks then (1 : R) else 0) =
          if α = β then 1 else 0 := fun β ↦ by
        simp only [show (suppVals u = β.blocks) ↔ (α = β) from
          ⟨fun h ↦ Composition.ext_iff.mpr h, fun h ↦ h ▸ rfl⟩]
      rw [Finset.sum_congr rfl fun β _ ↦ hcongr β, Finset.sum_ite_eq]
      simp [Finset.mem_filter]
    exact hsum.symm
  · simp only [hdeg, ↓reduceDIte]; rw [Eq.comm]
    exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (by rw [← sum_suppVals u, h, β.blocks_sum]) hdeg

theorem cyclicOrbitMonomialQSym_mem_homogeneous (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) :
    (cyclicOrbitMonomialQSym R C : MvPowerSeries ℕ+ R) ∈ cQSymHomogeneous R n :=
  ⟨isCyclicQuasisymmetric_cyclicOrbitSeries R C, isHomogeneous_cyclicOrbitSeries R C⟩
/-- `cyclicOrbitMonomialQSym R C` viewed in `cQSymHomogeneous R n`. -/
def cyclicOrbitMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ} (C : CyclicComposition n) :
    cQSymHomogeneous R n :=
  ⟨cyclicOrbitMonomialQSym R C, cyclicOrbitMonomialQSym_mem_homogeneous R C⟩
@[simp] theorem coe_cyclicOrbitMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) : (cyclicOrbitMonomialQSymHom R C : MvPowerSeries ℕ+ R) =
      (cyclicOrbitMonomialQSym R C : MvPowerSeries ℕ+ R) := by rfl
@[simp] theorem toCQSym_cyclicOrbitMonomialQSymHom (R : Type*) [CommSemiring R] {n : ℕ}
    (C : CyclicComposition n) : cQSymHomogeneous.toCQSym R n (cyclicOrbitMonomialQSymHom R C) =
      cyclicOrbitMonomialQSym R C := by rfl

/-! ### 4. Strict Inclusions $\mathrm{Sym}(R) \subsetneq \mathrm{cQSym}(R) \subsetneq
\mathrm{QSym}(R)$ -/

/-- For every nontrivial commutative semiring `R`, $\mathrm{cQSym}(R) < \mathrm{QSym}(R)$,
witnessed in degree $3$ by $M_{(1, 2)} \in \mathrm{QSym}_3(R) \setminus \mathrm{cQSym}_3(R)$. -/
theorem cQSym_lt_QSym (R : Type*) [CommSemiring R] [Nontrivial R] : cQSym R < QSym R := by
  refine lt_of_le_of_ne (cQSym_le_QSym R) fun heq ↦ ?_
  let α₁₂ : Composition 3 := ⟨[1, 2], fun {x} hx ↦ by
    rcases List.mem_cons.mp hx with rfl | h <;> simp_all, by decide⟩
  let f : QSym R := monomialQSym R α₁₂
  have hf_cq : (f : MvPowerSeries ℕ+ R) ∈ cQSym R := (SetLike.ext_iff.mp heq _).mpr f.2
  have hceq := (mem_cQSym_iff.mp hf_cq).1.coeff_eq_of_isRotated
    (u := canonicalFinsupp α₁₂) (v := canonicalFinsupp (Composition.rotate α₁₂ 1)) (by
      rw [suppVals_canonicalFinsupp, suppVals_canonicalFinsupp, Composition.rotate_blocks]
      exact ⟨1, rfl⟩)
  change MvPowerSeries.coeff (canonicalFinsupp α₁₂) (f : MvPowerSeries ℕ+ R) =
    MvPowerSeries.coeff (canonicalFinsupp (Composition.rotate α₁₂ 1))
      (f : MvPowerSeries ℕ+ R) at hceq
  simp only [f, coeff_monomialQSym, suppVals_canonicalFinsupp] at hceq
  have hne : (Composition.rotate α₁₂ 1).blocks ≠ α₁₂.blocks := by
    rw [Composition.rotate_blocks]; decide
  simp only [↓reduceIte, hne] at hceq; exact one_ne_zero hceq

/-- For every nontrivial commutative semiring `R`, $\mathrm{Sym}(R) < \mathrm{cQSym}(R)$,
witnessed in degree $6$ by $\widetilde{M}^{\mathrm{cyc}}_{[(1, 2, 3)]} \in \mathrm{cQSym}_6(R)
\setminus \mathrm{Sym}(R)$. -/
theorem Sym_lt_cQSym (R : Type*) [CommSemiring R] [Nontrivial R] : Sym R < cQSym R := by
  refine lt_of_le_of_ne (Sym_le_cQSym R) fun heq ↦ ?_
  let α₁₂₃ : Composition 6 := ⟨[1, 2, 3], fun {x} hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx <;> [omega;
      (rcases List.mem_cons.mp hx with rfl | hx <;> [omega; simp_all])], by decide⟩
  let α₁₃₂ : Composition 6 := ⟨[1, 3, 2], fun {x} hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx <;> [omega;
      (rcases List.mem_cons.mp hx with rfl | hx <;> [omega; simp_all])], by decide⟩
  let g : cQSym R := cyclicOrbitMonomialQSym R ⟦α₁₂₃⟧
  let σ : Equiv.Perm ℕ+ := Equiv.swap 2 3
  have hfin : {x : ℕ+ | σ x ≠ x}.Finite := ({2, 3} : Finset ℕ+).finite_toSet.subset fun x hx ↦ by
    by_contra hnot; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or]
      at hnot; exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  have hmap : Finsupp.equivMapDomain σ (canonicalFinsupp α₁₂₃) = canonicalFinsupp α₁₃₂ := by
    have hval : ∀ (β : Composition 6) (hlen : β.length = 3) (x : ℕ+), canonicalFinsupp β x =
        if h : (x : ℕ) - 1 < 3 then β.blocksFun ⟨(x : ℕ) - 1, hlen ▸ h⟩ else 0 := fun β hlen x ↦ by
      rw [canonicalFinsupp_def]; split_ifs with hx
      · conv_lhs => rw [show x = (⟨(x : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) from
          Subtype.ext (by change (x : ℕ) = (x : ℕ) - 1 + 1; have := x.pos; omega)]
        exact finsuppOfComp_apply_self (fun _ _ h ↦ Nat.succ_lt_succ h) ⟨(x : ℕ) - 1, hlen ▸ hx⟩
      · exact finsuppOfComp_apply_of_notMem_range fun ⟨k, hk⟩ ↦ hx (by
          have := congrArg PNat.val hk; change k.1 + 1 = (x : ℕ) at this; have := k.2; omega)
    ext x; rw [Finsupp.equivMapDomain_apply,
      congrArg (fun τ : Equiv.Perm ℕ+ ↦ τ x) (Equiv.symm_swap 2 3), hval _ rfl, hval _ rfl]
    rcases (by have := x.pos; omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ 3 < (x : ℕ))
      with hx | hx | hx | hgt <;> [obtain rfl : x = 1 := Subtype.ext hx;
        obtain rfl : x = 2 := Subtype.ext hx; obtain rfl : x = 3 := Subtype.ext hx; skip]
    · simp [Equiv.swap_apply_of_ne_of_ne, α₁₂₃, α₁₃₂, Composition.blocksFun]
    · simp [α₁₂₃, α₁₃₂, Composition.blocksFun]
    · simp [α₁₂₃, α₁₃₂, Composition.blocksFun]
    · rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; simp at hgt)
        (fun h ↦ by subst h; simp at hgt)]
      simp [show ¬(x : ℕ) - 1 < 3 by omega]
  have hceq :=
    (mem_Sym_iff.mp ((SetLike.ext_iff.mp heq _).mpr g.2)).1 σ hfin (canonicalFinsupp α₁₂₃)
  rw [hmap] at hceq
  change MvPowerSeries.coeff (canonicalFinsupp α₁₃₂) (g : MvPowerSeries ℕ+ R) =
    MvPowerSeries.coeff (canonicalFinsupp α₁₂₃) (g : MvPowerSeries ℕ+ R) at hceq
  have hne : (⟦α₁₃₂⟧ : CyclicComposition 6) ≠ ⟦α₁₂₃⟧ := fun hq ↦
    absurd (Quotient.exact hq : Composition.IsCyclicShift α₁₃₂ α₁₂₃) (by decide)
  simp only [g, coeff_cyclicOrbitMonomialQSym_canonicalFinsupp, ↓reduceIte, hne] at hceq
  exact one_ne_zero hceq.symm

/-! ### 5. Orbit-Sum Free $R$-Module Basis of $\mathrm{cQSym}_n(R)$ -/

private def cyclicOrbitCoordEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    cQSymHomogeneous R n ≃ₗ[R] (CyclicComposition n → R) where
  toFun f C := Quotient.liftOn C
    (fun α ↦ MvPowerSeries.coeff (canonicalFinsupp α) (f : MvPowerSeries ℕ+ R))
    fun α β h ↦ (cQSymHomogeneous.isCyclicQuasisymmetric f).coeff_eq_of_isRotated (by
      rw [suppVals_canonicalFinsupp, suppVals_canonicalFinsupp]
      exact (Composition.cyclicShiftSetoid_rel α β).mp h)
  map_add' _ _ := by ext C; induction C using Quotient.ind; simp
  map_smul' _ _ := by ext C; induction C using Quotient.ind; simp
  invFun c := ∑ C : CyclicComposition n, c C • cyclicOrbitMonomialQSymHom R C
  left_inv f := by
    apply cQSymHomogeneous.ext_coeff; intro u; rw [Submodule.coe_sum, map_sum]
    by_cases hdeg : u.degree = n
    · let β : Composition n :=
        ⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk, (sum_suppVals u).trans hdeg⟩
      have hcongr : ∀ C : CyclicComposition n, MvPowerSeries.coeff u
          (((Quotient.liftOn C (fun α ↦ MvPowerSeries.coeff (canonicalFinsupp α)
              (f : MvPowerSeries ℕ+ R)) fun α β h ↦
              (cQSymHomogeneous.isCyclicQuasisymmetric f).coeff_eq_of_isRotated (by
                rw [suppVals_canonicalFinsupp, suppVals_canonicalFinsupp]
                exact (Composition.cyclicShiftSetoid_rel α β).mp h)) •
            cyclicOrbitMonomialQSymHom R C : cQSymHomogeneous R n) : MvPowerSeries ℕ+ R) =
          if (⟦β⟧ : CyclicComposition n) = C then
            MvPowerSeries.coeff (canonicalFinsupp β) (f : MvPowerSeries ℕ+ R) else 0 := fun C ↦ by
        simp only [SetLike.val_smul, coe_cyclicOrbitMonomialQSymHom, map_smul,
          coeff_cyclicOrbitMonomialQSym, hdeg, ↓reduceDIte, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs with h
        · rw [← h, Quotient.liftOn_mk]
        · rfl
      rw [Finset.sum_congr rfl fun C _ ↦ hcongr C, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact (cQSymHomogeneous.isCyclicQuasisymmetric f).coeff_eq_of_isRotated
        (suppVals_canonicalFinsupp β ▸ List.IsRotated.refl _)
    · rw [MvPowerSeries.IsHomogeneous.coeff_eq_zero (cQSymHomogeneous.isHomogeneous f) hdeg,
        Eq.comm, Finset.sum_eq_zero]; intro C _
      simp [MvPowerSeries.IsHomogeneous.coeff_eq_zero
        (mem_cQSymHomogeneous_iff.mp (cyclicOrbitMonomialQSym_mem_homogeneous R C)).2 hdeg]
  right_inv c := by
    ext C; induction C using Quotient.ind with
    | _ α =>
      simp only [Quotient.liftOn_mk, Submodule.coe_sum, SetLike.val_smul,
        coe_cyclicOrbitMonomialQSymHom, map_sum, map_smul,
        coeff_cyclicOrbitMonomialQSym_canonicalFinsupp, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp

/-- The multiplicity-free orbit-sum basis
$\{\widetilde{M}^{\mathrm{cyc}}_C\}_{C \in \mathrm{cComp}_n}$ of $\mathrm{cQSym}_n(R)$ over any
commutative semiring $R$. -/
def cyclicOrbitMonomialBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Basis (CyclicComposition n) R (cQSymHomogeneous R n) :=
  Module.Basis.ofEquivFun (cyclicOrbitCoordEquiv R n)
@[simp] theorem cyclicOrbitMonomialBasis_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (C : CyclicComposition n) :
    cyclicOrbitMonomialBasis R n C = cyclicOrbitMonomialQSymHom R C := by
  classical
  rw [cyclicOrbitMonomialBasis, Module.Basis.coe_ofEquivFun]
  change ∑ D : CyclicComposition n, ((Pi.single C (1 : R) : CyclicComposition n → R) D) •
      cyclicOrbitMonomialQSymHom R D = cyclicOrbitMonomialQSymHom R C
  rw [Finset.sum_eq_single C (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ C) h)]
  simp
@[simp] theorem cyclicOrbitMonomialBasis_repr_mk (R : Type*) [CommSemiring R] {n : ℕ}
    (f : cQSymHomogeneous R n) (α : Composition n) :
    (cyclicOrbitMonomialBasis R n).repr f ⟦α⟧ =
      MvPowerSeries.coeff (canonicalFinsupp α) (f : MvPowerSeries ℕ+ R) := by rfl

/-- Cardinality equality $|\mathrm{cComp}_n| = |c2_0^{[n]}|$ for $n \ge 1$. -/
theorem card_cyclicComposition_eq_card_cyclicNonemptySubset {n : ℕ} (hn : 0 < n) :
    Fintype.card (CyclicComposition n) = Fintype.card (CyclicNonemptySubset n) :=
  Fintype.card_congr (cyclicSubsetCompEquiv hn).symm

end Quasisymmetric

end PaperLib

end
