module

public import PaperLib.RepresentationTheory.PadicGL.ParabolicStabilizer

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Odd Parabolic Double-Coset Classification and `GL_5` Orbit Geometry

General Appendix A `(P_{l,2n+1-l}, Sp_{2n})` double-coset classification
`oddParabolicOrbit_decomp` in `GL_{2n+1}(F)` and the explicit 3-orbit geometry of
`P_{1,4}(F) \ GL_5(F) / Sp_4(F)` (`gl5_three_orbit_decomp`, openness of the affine chart and open
orbit, and Levi projections of all three orbit stabilizers).

## Main declarations

* `PadicGL.oddParabolicOrbit_decomp`: unique double-coset decomposition of `GL_{2n+1}(F)` indexed
  by `PadicGL.OddOrbitIndex`.
* `PadicGL.gl5ShiftPerm`, `PadicGL.gl5ShiftUnit`, `PadicGL.gl5ClosedBlock`.
* `PadicGL.gl5_three_orbit_decomp`, `PadicGL.gl5_isOpen_affineChart`,
  `PadicGL.gl5_isOpen_openOrbit`.
* `PadicGL.gl5_stab_omega_leviProj_range`, `PadicGL.gl5_stab_open_leviProj_range`,
  `PadicGL.gl5_stab_closed_leviProj_contains`, `PadicGL.exists_wittOrbit_nontrivial`.
-/

@[expose] public section

open Matrix Finset Module
open scoped Pointwise

namespace PadicGL

open PaperLib.ZelevinskyLanglands

/-! ### Section 1: Appendix A odd parabolic orbit decomposition -/

section OddParabolicOrbits

private def OddOrbitIndex.secondCellKey {l : ℕ} : OddOrbitIndex l → Option (ℕ × Fin 3)
  | .cell1 _ _ => none
  | .cell2_1 a _ => some (a, 0)
  | .cell2_2 a _ => some (a, 1)
  | .cell2_3 a _ => some (a, 2)

private lemma OddOrbitIndex.eq_of_secondCellKey_eq {l : ℕ} {x y : OddOrbitIndex l}
    (hx : x.secondCellKey.isSome) (h : x.secondCellKey = y.secondCellKey) : x = y := by
  cases x <;> cases y <;> simp_all [OddOrbitIndex.secondCellKey]

private lemma reindexGL_val {F : Type*} [CommRing F] {m k : ℕ} (h : m = k)
    (g : GL (Fin m) F) (i j : Fin k) :
    ((Equiv.reindexGL (finCongr h) F) g).val i j =
      g.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply]; congr 1

private lemma secondCell_doubleCoset_iff {F : Type*} [Field F] {n l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (a : ℕ) (v₁ v₂ : Fin (2 * n) → F) :
    let P : Set (GL (Fin (2 * n + 1)) F) :=
      (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set _)
    let H : Set (GL (Fin (2 * n + 1)) F) := (antiDiagSymplecticOdd F n : Set _)
    let ω := swapLastUnit F (n := n) (l := l) hl (by omega)
    let w := grassmannRep F n (l - 1) a
    ω * unipotentLastCol F (w.val.mulVec v₂) * embedUpperLeft (2 * n) w ∈
        P * {ω * unipotentLastCol F (w.val.mulVec v₁) * embedUpperLeft (2 * n) w} * H ↔
      ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
        s.val.mulVec v₂ - v₁ ∈ grassmannModelSubspace F n (l - 1) a := by
  intro P H ω w; simp only [Set.mem_mul, Set.mem_singleton_iff]
  have hvec_rel : ∀ s : GL (Fin (2 * n)) F,
      w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁) =
        w.val.mulVec v₂ + (w * s⁻¹ * w⁻¹).val.mulVec (-(w.val.mulVec v₁)) := fun s ↦ by
    rw [Matrix.mulVec_sub, Matrix.mulVec_neg, sub_eq_add_neg]; congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
      show w * s⁻¹ * w⁻¹ * w = w * s⁻¹ by group]
  constructor
  · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, _, ⟨s, hs, rfl⟩, hEq⟩
    have hconj : ω * unipotentLastCol F (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) *
        embedUpperLeft (2 * n) (w * s⁻¹ * w⁻¹) * ω⁻¹ = p := by
      have hp_eq : p = ω * unipotentLastCol F (w.val.mulVec v₂) *
          (embedUpperLeft (2 * n) (w * s⁻¹ * w⁻¹) * unipotentLastCol F (-(w.val.mulVec v₁))) *
          ω⁻¹ := by
        rw [map_mul (embedUpperLeft (2 * n)), map_mul (embedUpperLeft (2 * n)),
          map_inv (embedUpperLeft (2 * n)), map_inv (embedUpperLeft (2 * n)),
          ← unipotentLastCol_inv]
        calc p = (p * (ω * unipotentLastCol F (w.val.mulVec v₁) * embedUpperLeft (2 * n) w) *
                embedUpperLeft (2 * n) s) * (embedUpperLeft (2 * n) s)⁻¹ *
                (embedUpperLeft (2 * n) w)⁻¹ * (unipotentLastCol F (w.val.mulVec v₁))⁻¹ * ω⁻¹ := by
              group
          _ = _ := by rw [hEq]; group
      rw [hp_eq, embedUpperLeft_mul_unipotentLastCol, hvec_rel s, ← unipotentLastCol_mul]; group
    obtain ⟨hm, hx⟩ := (omega_conj_mirabolic_mem hl hln _ _).mp (hconj.symm ▸ hp)
    have hwsP : w * s * w⁻¹ ∈ twoBlockParabolicFin F (l - 1) (by omega) :=
      (show w * s * w⁻¹ = (w * s⁻¹ * w⁻¹)⁻¹ by group) ▸ Subgroup.inv_mem _ hm
    refine ⟨s, (mem_grassmannStabilizer_iff (by omega) a).mpr ⟨hs, hwsP⟩, ?_⟩
    have hmem : (w * s * w⁻¹).val.mulVec (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) ∈
        stdSpan F (N := 2 * n) (l - 1) :=
      ((mem_twoBlockParabolicFin_iff_map_stdSpan (by omega) _).mp hwsP) ▸
        Submodule.mem_map_of_mem hx
    have hveq : (w * s * w⁻¹).val.mulVec (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) =
        w.val.mulVec (s.val.mulVec v₂ - v₁) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, show w * s * w⁻¹ * w = w * s by group,
        Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [hveq] at hmem; rw [grassmannModelSubspace_def]
    exact ⟨w.val.mulVec (s.val.mulVec v₂ - v₁), hmem, by
      change w.inv.mulVec (w.val.mulVec _) = _
      rw [Matrix.mulVec_mulVec, w.inv_val, Matrix.one_mulVec]⟩
  · rintro ⟨s, hs, hdiff⟩
    obtain ⟨hsSp, hwsP⟩ := (mem_grassmannStabilizer_iff (by omega) a).mp hs
    have hsinv : w * s⁻¹ * w⁻¹ ∈ twoBlockParabolicFin F (l - 1) (by omega) :=
      (show w * s⁻¹ * w⁻¹ = (w * s * w⁻¹)⁻¹ by group) ▸ Subgroup.inv_mem _ hwsP
    have hx_mem : w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁) ∈ stdSpan F (N := 2 * n) (l - 1) := by
      rw [grassmannModelSubspace_def] at hdiff; rcases hdiff with ⟨u, hu, hu_eq⟩
      have hu' : w.val.mulVec (s.val.mulVec v₂ - v₁) = u := by
        have h1 := congrArg (Matrix.toLin' w.val) hu_eq
        simp only [Matrix.toLin'_apply] at h1
        rw [Matrix.mulVec_mulVec, w.val_inv, Matrix.one_mulVec] at h1; exact h1.symm
      have hmem : (w * s⁻¹ * w⁻¹).val.mulVec u ∈ stdSpan F (N := 2 * n) (l - 1) :=
        ((mem_twoBlockParabolicFin_iff_map_stdSpan (by omega) _).mp hsinv) ▸
          Submodule.mem_map_of_mem hu
      have hveq : (w * s⁻¹ * w⁻¹).val.mulVec u = w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁) := by
        rw [← hu', Matrix.mulVec_mulVec, ← Units.val_mul,
          show w * s⁻¹ * w⁻¹ * w = w * s⁻¹ by group, Units.val_mul, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_mulVec]
      rwa [hveq] at hmem
    let p : GL (Fin (2 * n + 1)) F :=
      ω * unipotentLastCol F (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) *
        embedUpperLeft (2 * n) (w * s⁻¹ * w⁻¹) * ω⁻¹
    have hp : p ∈ twoBlockParabolicFin F l (by omega) :=
      (omega_conj_mirabolic_mem hl hln _ _).mpr ⟨hsinv, hx_mem⟩
    refine ⟨p * (ω * unipotentLastCol F (w.val.mulVec v₁) * embedUpperLeft (2 * n) w),
      ⟨p, hp, _, rfl, rfl⟩, embedUpperLeft (2 * n) s, ⟨s, hsSp, rfl⟩, ?_⟩
    have hsum : w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁) +
        (w * s⁻¹ * w⁻¹).val.mulVec (w.val.mulVec v₁) = w.val.mulVec v₂ := by
      rw [hvec_rel s, Matrix.mulVec_neg]; abel
    calc p * (ω * unipotentLastCol F (w.val.mulVec v₁) * embedUpperLeft (2 * n) w) *
            embedUpperLeft (2 * n) s
        = ω * unipotentLastCol F (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) *
            (embedUpperLeft (2 * n) (w * s⁻¹ * w⁻¹) * unipotentLastCol F (w.val.mulVec v₁)) *
            embedUpperLeft (2 * n) w * embedUpperLeft (2 * n) s := by dsimp only [p]; group
      _ = ω * (unipotentLastCol F (w.val.mulVec (v₂ - s⁻¹.val.mulVec v₁)) *
            unipotentLastCol F ((w * s⁻¹ * w⁻¹).val.mulVec (w.val.mulVec v₁))) *
            (embedUpperLeft (2 * n) (w * s⁻¹ * w⁻¹) * embedUpperLeft (2 * n) w *
              embedUpperLeft (2 * n) s) := by rw [embedUpperLeft_mul_unipotentLastCol]; group
      _ = _ := by
            rw [unipotentLastCol_mul, hsum, ← map_mul (embedUpperLeft (2 * n)),
              ← map_mul (embedUpperLeft (2 * n))]; congr 2; group

/-- **Odd parabolic $(P_{l,2n+1-l}, \mathrm{Sp}_{2n})$-double coset decomposition**: for
$1 \le l \le n$, every $g \in \mathrm{GL}_{2n+1}(F)$ lies in
$P_{l,2n+1-l} \cdot g_\alpha \cdot \mathrm{Sp}_{2n}(F)$ for a unique
$\alpha : \mathrm{OddOrbitIndex}\ l$. -/
theorem oddParabolicOrbit_decomp (F : Type*) [Field F] {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (g : GL (Fin (2 * n + 1)) F) :
    ∃! idx : OddOrbitIndex l,
      g ∈ (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set (GL (Fin (2 * n + 1)) F)) *
        {oddOrbitRepOfIndex F hl hln idx} *
        (antiDiagSymplecticOdd F n : Set (GL (Fin (2 * n + 1)) F)) := by
  let P : Set (GL (Fin (2 * n + 1)) F) :=
    (twoBlockParabolicFin F l (by omega : l ≤ 2 * n + 1) : Set _)
  let H : Set (GL (Fin (2 * n + 1)) F) := (antiDiagSymplecticOdd F n : Set _)
  let Q : Set (GL (Fin (2 * n + 1)) F) := (mirabolicSubgroup F (2 * n + 1) : Set _)
  let ω := swapLastUnit F (n := n) (l := l) hl (by omega)
  obtain ⟨hunion, hdisj⟩ := mirabolicDoubleCoset_decomp F hl hln
  have hH_le_Q : H ⊆ Q := by rintro _ ⟨h, -, rfl⟩; exact embedUpperLeft_mem_mirabolicSubgroup h
  have hcell1_sub : ∀ a ha, P * {oddOrbitRepOfIndex F hl hln (.cell1 a ha)} * H ⊆ P * Q := by
    rintro a ha _ ⟨_, ⟨p, hp, _, rfl, rfl⟩, h, hh, rfl⟩
    refine ⟨p, hp, oddOrbitRep1 F n l a * h,
      Subgroup.mul_mem _ (by rw [oddOrbitRep1_def]; exact embedUpperLeft_mem_mirabolicSubgroup _)
        (hH_le_Q hh), ?_⟩
    change p * (oddOrbitRep1 F n l a * h) = p * oddOrbitRep1 F n l a * h; group
  have hcell2_sub : ∀ (idx : OddOrbitIndex l), idx.secondCellKey.isSome →
      P * {oddOrbitRepOfIndex F hl hln idx} * H ⊆ P * {ω} * Q := by
    have hmk : ∀ (i : Fin 3) (a : ℕ), P * {oddOrbitRep2 F hl hln i a} * H ⊆ P * {ω} * Q := by
      rintro i a _ ⟨_, ⟨p, hp, _, rfl, rfl⟩, h, hh, rfl⟩
      refine ⟨p * ω, ⟨p, hp, ω, rfl, rfl⟩,
        unipotentLastCol F ((grassmannRep F n (l - 1) a).val.mulVec (oddOrbitFiberVec F n l i a)) *
          embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a) * h,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (unipotentLastCol_mem_mirabolicSubgroup _)
          (embedUpperLeft_mem_mirabolicSubgroup _)) (hH_le_Q hh), ?_⟩
      change p * ω * (unipotentLastCol F _ * _ * h) = p * oddOrbitRep2 F hl hln i a * h
      rw [oddOrbitRep2_def]; dsimp only [ω]; group
    intro idx hne
    cases idx with
    | cell1 a ha => simp [OddOrbitIndex.secondCellKey] at hne
    | cell2_1 a _ => exact hmk 0 a
    | cell2_2 a _ => exact hmk 1 a
    | cell2_3 a _ => exact hmk 2 a
  have hu_ul : ∀ (x : Fin (2 * n) → F) (g0 : GL (Fin (2 * n)) F) (i j : Fin (2 * n)),
      (unipotentLastCol F x * embedUpperLeft (2 * n) g0).val i.castSucc j.castSucc = g0.val i j :=
    fun x g0 i j ↦ by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [Fin.ext_iff, show i.1 ≠ k.1 from fun h ↦ hki (Fin.ext h.symm),
          show k.1 ≠ 2 * n by omega]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [i.2, j.2]
  have hbase_unique : ∀ (a₁ a₂ : ℕ) (ha₁ : a₁ ≤ (l - 1) / 2)
      (ha₂ : a₂ ≤ (l - 1) / 2) (i₁ i₂ : Fin 3),
      (P * {oddOrbitRep2 F hl hln i₁ a₁} * H) ∩ (P * {oddOrbitRep2 F hl hln i₂ a₂} * H) ≠ ∅ →
      a₁ = a₂ := fun a₁ a₂ ha₁ ha₂ i₁ i₂ hne ↦ by
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨_, ⟨_, ⟨p₁, hp₁, _, rfl, rfl⟩,
      _, ⟨h₁, hh₁, rfl⟩, hEq1⟩, ⟨_, ⟨p₂, hp₂, _, rfl, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, hEq2⟩⟩
    have h12 : p₂ * oddOrbitRep2 F hl hln i₂ a₂ * embedUpperLeft (2 * n) h₂ =
        p₁ * oddOrbitRep2 F hl hln i₁ a₁ * embedUpperLeft (2 * n) h₁ := hEq2.trans hEq1.symm
    let v₁ := (grassmannRep F n (l - 1) a₁).val.mulVec (oddOrbitFiberVec F n l i₁ a₁)
    let v₂ := (grassmannRep F n (l - 1) a₂).val.mulVec (oddOrbitFiberVec F n l i₂ a₂)
    have hq_rel : ω⁻¹ * (p₂⁻¹ * p₁) * ω * (unipotentLastCol F v₁ *
        embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁) * embedUpperLeft (2 * n) h₁) =
        unipotentLastCol F v₂ * embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₂) *
          embedUpperLeft (2 * n) h₂ := by
      rw [oddOrbitRep2_def, oddOrbitRep2_def] at h12
      change p₂ * (ω * unipotentLastCol F v₂ *
          embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₂)) * embedUpperLeft (2 * n) h₂ =
        p₁ * (ω * unipotentLastCol F v₁ *
          embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁)) * embedUpperLeft (2 * n) h₁ at h12
      calc _ = ω⁻¹ * p₂⁻¹ * (p₁ * (ω * unipotentLastCol F v₁ *
              embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁)) *
              embedUpperLeft (2 * n) h₁) := by group
        _ = ω⁻¹ * p₂⁻¹ * (p₂ * (ω * unipotentLastCol F v₂ *
              embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₂)) *
              embedUpperLeft (2 * n) h₂) := by rw [← h12]
        _ = _ := by group
    have hq : ω⁻¹ * (p₂⁻¹ * p₁) * ω ∈ mirabolicSubgroup F (2 * n + 1) := by
      have h1 : ω⁻¹ * (p₂⁻¹ * p₁) * ω = (unipotentLastCol F v₂ *
          embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₂) * embedUpperLeft (2 * n) h₂) *
          (unipotentLastCol F v₁ * embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁) *
            embedUpperLeft (2 * n) h₁)⁻¹ := by rw [← hq_rel]; group
      rw [h1]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (unipotentLastCol_mem_mirabolicSubgroup _) (embedUpperLeft_mem_mirabolicSubgroup _))
        (embedUpperLeft_mem_mirabolicSubgroup _)) (Subgroup.inv_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (unipotentLastCol_mem_mirabolicSubgroup _)
        (embedUpperLeft_mem_mirabolicSubgroup _)) (embedUpperLeft_mem_mirabolicSubgroup _)))
    obtain ⟨x0, m0, hm0_eq⟩ := mirabolicSubgroup_factor F hq
    have hm0P : m0 ∈ twoBlockParabolicFin F (l - 1) (by omega) :=
      ((omega_conj_mirabolic_mem hl hln x0 m0).mp (by
        have : ω * unipotentLastCol F x0 * embedUpperLeft (2 * n) m0 * ω⁻¹ = p₂⁻¹ * p₁ := by
          rw [mul_assoc ω, ← hm0_eq]; group
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₂) hp₁)).1
    have hupper : m0 * grassmannRep F n (l - 1) a₁ * h₁ = grassmannRep F n (l - 1) a₂ * h₂ := by
      rw [hm0_eq] at hq_rel
      have hlhs : unipotentLastCol F x0 * embedUpperLeft (2 * n) m0 *
          (unipotentLastCol F v₁ * embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁) *
            embedUpperLeft (2 * n) h₁) =
          unipotentLastCol F (x0 + m0.val.mulVec v₁) *
            embedUpperLeft (2 * n) (m0 * grassmannRep F n (l - 1) a₁ * h₁) := by
        calc _ = unipotentLastCol F x0 * (embedUpperLeft (2 * n) m0 * unipotentLastCol F v₁) *
                (embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁) *
                  embedUpperLeft (2 * n) h₁) := by group
          _ = (unipotentLastCol F x0 * unipotentLastCol F (m0.val.mulVec v₁)) *
                (embedUpperLeft (2 * n) m0 * embedUpperLeft (2 * n) (grassmannRep F n (l - 1) a₁) *
                  embedUpperLeft (2 * n) h₁) := by rw [embedUpperLeft_mul_unipotentLastCol]; group
          _ = _ := by rw [unipotentLastCol_mul, ← map_mul (embedUpperLeft (2 * n)),
                ← map_mul (embedUpperLeft (2 * n))]
      rw [hlhs, mul_assoc (unipotentLastCol F v₂), ← map_mul (embedUpperLeft (2 * n))] at hq_rel
      apply Units.ext; ext i j
      have h0 := congrArg (fun M : GL (Fin (2 * n + 1)) F ↦ M.val i.castSucc j.castSucc) hq_rel
      rw [hu_ul, hu_ul] at h0; exact h0
    obtain ⟨_, _, huniq⟩ := wittGrassmannOrbit_decomp F (by omega : l - 1 ≤ n)
      (grassmannRep F n (l - 1) a₂ * h₂)
    exact (huniq a₁ ⟨ha₁, ⟨m0 * grassmannRep F n (l - 1) a₁,
      ⟨m0, hm0P, grassmannRep F n (l - 1) a₁, rfl, rfl⟩, h₁, hh₁, hupper⟩⟩).trans
      (huniq a₂ ⟨ha₂, ⟨1 * grassmannRep F n (l - 1) a₂,
        ⟨1, Subgroup.one_mem _, grassmannRep F n (l - 1) a₂, rfl, rfl⟩, h₂, hh₂, by simp⟩⟩).symm
  have hg_mem : g ∈ (P * Q) ∪ (P * {ω} * Q) := by rw [hunion]; trivial
  rcases hg_mem with ⟨p, hp, q, hq, rfl⟩ | ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
  · obtain ⟨x, m, rfl⟩ := mirabolicSubgroup_factor F hq
    obtain ⟨a, ⟨ha, ⟨_, ⟨p0, hp0, _, rfl, rfl⟩, h0, hh0, hm_eq⟩⟩, huniq⟩ :=
      wittGrassmannOrbit_decomp F hln m
    change p0 * grassmannRep F n l a * h0 = m at hm_eq
    have hex : p * (unipotentLastCol F x * embedUpperLeft (2 * n) m) ∈
        P * {oddOrbitRepOfIndex F hl hln (.cell1 a ha)} * H := by
      have hp0' : embedUpperLeft (2 * n) p0 ∈ twoBlockParabolicFin F l (by omega) := by
        rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
        by_cases hilt : i.1 < 2 * n
        · simp [hilt, show j.1 < 2 * n by omega,
            (mem_twoBlockParabolicFin_iff (by omega)).mp hp0 ⟨i.1, hilt⟩ ⟨j.1, by omega⟩ hi hj]
        · simp [hilt, show j.1 < 2 * n by omega]
      refine ⟨(p * unipotentLastCol F x * embedUpperLeft (2 * n) p0) * oddOrbitRep1 F n l a,
        ⟨p * unipotentLastCol F x * embedUpperLeft (2 * n) p0,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hp
            (unipotentLastCol_mem_twoBlockParabolicFin (by omega) x)) hp0',
          oddOrbitRep1 F n l a, rfl, rfl⟩, embedUpperLeft (2 * n) h0, ⟨h0, hh0, rfl⟩, ?_⟩
      change p * unipotentLastCol F x * embedUpperLeft (2 * n) p0 * oddOrbitRep1 F n l a *
        embedUpperLeft (2 * n) h0 = p * (unipotentLastCol F x * embedUpperLeft (2 * n) m)
      rw [← hm_eq, oddOrbitRep1_def, map_mul (embedUpperLeft (2 * n)),
        map_mul (embedUpperLeft (2 * n))]; group
    refine ⟨.cell1 a ha, hex, fun idx hidx ↦ ?_⟩
    cases idx with
    | cell1 b hb =>
      congr 1; rcases hidx with ⟨_, ⟨p', hp', _, rfl, rfl⟩, _, ⟨h', hh', rfl⟩, hEq⟩
      change p' * oddOrbitRep1 F n l b * embedUpperLeft (2 * n) h' =
        p * (unipotentLastCol F x * embedUpperLeft (2 * n) m) at hEq
      have hrel : (p'⁻¹ * p * unipotentLastCol F x) * embedUpperLeft (2 * n) m =
          embedUpperLeft (2 * n) (grassmannRep F n l b * h') := by
        rw [map_mul (embedUpperLeft (2 * n)), ← oddOrbitRep1_def]
        calc _ = p'⁻¹ * (p * (unipotentLastCol F x * embedUpperLeft (2 * n) m)) := by group
          _ = p'⁻¹ * (p' * oddOrbitRep1 F n l b * embedUpperLeft (2 * n) h') := by rw [← hEq]
          _ = _ := by group
      have hp1 : p'⁻¹ * p * unipotentLastCol F x ∈ twoBlockParabolicFin F l (by omega) :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp') hp)
          (unipotentLastCol_mem_twoBlockParabolicFin (by omega) x)
      have hq1 : p'⁻¹ * p * unipotentLastCol F x ∈ mirabolicSubgroup F (2 * n + 1) := by
        rw [show p'⁻¹ * p * unipotentLastCol F x =
          embedUpperLeft (2 * n) (grassmannRep F n l b * h' * m⁻¹) by
            rw [map_mul (embedUpperLeft (2 * n)), map_inv (embedUpperLeft (2 * n)), ← hrel]; group]
        exact embedUpperLeft_mem_mirabolicSubgroup _
      obtain ⟨x1, m1, hm1_eq⟩ := mirabolicSubgroup_factor F hq1
      have hm1P : m1 ∈ twoBlockParabolicFin F l (by omega) := by
        rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
        have h0 := (mem_twoBlockParabolicFin_iff (by omega)).mp hp1 i.castSucc j.castSucc hi hj
        rwa [hm1_eq, hu_ul] at h0
      have hm_eq' : m1 * m = grassmannRep F n l b * h' := by
        apply Units.ext; ext i j
        have h0 := congrArg (fun M : GL (Fin (2 * n + 1)) F ↦ M.val i.castSucc j.castSucc) hrel
        rw [hm1_eq, mul_assoc (unipotentLastCol F x1), ← map_mul (embedUpperLeft (2 * n)),
          hu_ul] at h0
        simpa [i.2, j.2] using h0
      exact huniq b ⟨hb, ⟨m1⁻¹ * grassmannRep F n l b, ⟨m1⁻¹, Subgroup.inv_mem _ hm1P,
        grassmannRep F n l b, rfl, rfl⟩, h', hh', by
          change m1⁻¹ * grassmannRep F n l b * h' = m; rw [mul_assoc, ← hm_eq']; group⟩⟩
    | cell2_1 b hb | cell2_2 b hb | cell2_3 b hb =>
      exact absurd (hcell2_sub _ rfl hidx) (Set.disjoint_left.mp hdisj (hcell1_sub a ha hex))
  · obtain ⟨x, m, rfl⟩ := mirabolicSubgroup_factor F hq
    obtain ⟨a, ⟨ha, ⟨_, ⟨p0, hp0, _, rfl, rfl⟩, h0, hh0, hm_eq⟩⟩, _⟩ :=
      wittGrassmannOrbit_decomp F (by omega : l - 1 ≤ n) m
    change p0 * grassmannRep F n (l - 1) a * h0 = m at hm_eq
    let w := grassmannRep F n (l - 1) a; let v : Fin (2 * n) → F := (p0 * w).inv.mulVec x
    let V := grassmannModelSubspace F n (l - 1) a
    let R := V ⊓ (symplecticBilinForm F n).orthogonal V
    have hreduce : p * ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m) ∈
        P * {ω * unipotentLastCol F (w.val.mulVec v) * embedUpperLeft (2 * n) w} * H := by
      have hp0_conj : ω * embedUpperLeft (2 * n) p0 * ω⁻¹ ∈
          twoBlockParabolicFin F l (by omega) := by
        have h1 := (omega_conj_mirabolic_mem hl hln 0 p0).mpr ⟨hp0, Submodule.zero_mem _⟩
        rwa [unipotentLastCol_zero, mul_one] at h1
      have hv_eq : p0.inv.mulVec x = w.val.mulVec v := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec]
        change p0⁻¹.val.mulVec x = (w * (p0 * w)⁻¹).val.mulVec x
        rw [show w * (p0 * w)⁻¹ = p0⁻¹ by group]
      refine ⟨(p * (ω * embedUpperLeft (2 * n) p0 * ω⁻¹)) *
          (ω * unipotentLastCol F (w.val.mulVec v) * embedUpperLeft (2 * n) w),
        ⟨p * (ω * embedUpperLeft (2 * n) p0 * ω⁻¹), Subgroup.mul_mem _ hp hp0_conj, _, rfl, rfl⟩,
        embedUpperLeft (2 * n) h0, ⟨h0, hh0, rfl⟩, ?_⟩
      change p * (ω * embedUpperLeft (2 * n) p0 * ω⁻¹) *
        (ω * unipotentLastCol F (w.val.mulVec v) * embedUpperLeft (2 * n) w) *
        embedUpperLeft (2 * n) h0 = p * ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m)
      rw [← hm_eq, map_mul (embedUpperLeft (2 * n)), map_mul (embedUpperLeft (2 * n)),
        ← mul_assoc (unipotentLastCol F x), ← mul_assoc (unipotentLastCol F x),
        unipotentLastCol_mul_embedUpperLeft, hv_eq]; dsimp only [w]; group
    have htrans : ∀ (idx : OddOrbitIndex l) (i : Fin 3),
        oddOrbitRepOfIndex F hl hln idx = oddOrbitRep2 F hl hln i a →
        (∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
          s.val.mulVec v - oddOrbitFiberVec F n l i a ∈ V) →
        p * ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m) ∈
          P * {oddOrbitRepOfIndex F hl hln idx} * H := fun idx i hrep hs ↦ by
      rw [hrep]; rcases hreduce with ⟨_, ⟨p₁, hp₁, _, rfl, rfl⟩, h₁, hh₁, hEq1⟩
      rcases (secondCell_doubleCoset_iff hl hln a (oddOrbitFiberVec F n l i a) v).mpr hs with
        ⟨_, ⟨p₂, hp₂, _, rfl, rfl⟩, h₂, hh₂, hEq2⟩
      rw [← oddOrbitRep2_def F hl hln i a] at hEq2
      refine ⟨(p₁ * p₂) * oddOrbitRep2 F hl hln i a,
        ⟨p₁ * p₂, Subgroup.mul_mem _ hp₁ hp₂, _, rfl, rfl⟩,
        h₂ * h₁, Subgroup.mul_mem _ hh₂ hh₁, ?_⟩
      change (p₁ * p₂) * oddOrbitRep2 F hl hln i a * (h₂ * h₁) = _
      change p₁ * _ * h₁ = _ at hEq1; change p₂ * oddOrbitRep2 F hl hln i a * h₂ = _ at hEq2
      rw [← hEq1, ← hEq2]; group
    have hS_pres : ∀ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
        V.map (Matrix.toLin' s.val) = V ∧ R.map (Matrix.toLin' s.val) = R := fun s hs ↦ by
      obtain ⟨hsSp, hws⟩ := (mem_grassmannStabilizer_iff (by omega) a).mp hs
      have hV : V.map (Matrix.toLin' s.val) = V := by
        have h1 := (mem_twoBlockParabolicFin_iff_map_stdSpan (by omega) _).mp hws
        have hV_eq : V = (stdSpan F (N := 2 * n) (l - 1)).map (Matrix.toLin' w⁻¹.val) :=
          grassmannModelSubspace_def F n (l - 1) a
        rw [hV_eq, map_toLin'_mul]
        have h2 := congrArg (Submodule.map (Matrix.toLin' w⁻¹.val)) h1
        rw [map_toLin'_mul] at h2
        rwa [show w⁻¹ * (grassmannRep F n (l - 1) a * s * (grassmannRep F n (l - 1) a)⁻¹) =
          s * w⁻¹ by dsimp only [w]; group] at h2
      refine ⟨hV, ?_⟩; ext z; simp only [Submodule.mem_map]
      refine ⟨fun ⟨u, ⟨huV, huO⟩, hzu⟩ ↦ hzu ▸ ⟨hV ▸ Submodule.mem_map_of_mem huV,
          LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ by
            rw [← hV] at hy; rcases hy with ⟨y0, hy0, rfl⟩
            exact (symplecticBilinForm_mulVec_of_mem hsSp y0 u).trans
              (LinearMap.BilinForm.mem_orthogonal_iff.mp huO y0 hy0)⟩,
        fun ⟨hzV, hzO⟩ ↦ ?_⟩
      have hzV' : z ∈ V.map (Matrix.toLin' s.val) := hV.symm ▸ hzV
      rcases hzV' with ⟨u, huV, rfl⟩
      exact ⟨u, ⟨huV, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hyV ↦
        (symplecticBilinForm_mulVec_of_mem hsSp y u).symm ▸
          LinearMap.BilinForm.mem_orthogonal_iff.mp hzO _ (hV ▸ Submodule.mem_map_of_mem hyV)⟩, rfl⟩
    have hv1_nV : oddOrbitFiberVec F n l 1 a ∉ V := fun h ↦ by
      have h0 := (mem_grassmannModelSubspace_iff (by omega) (by omega) _).mp h
        ⟨l - 1 - a, by omega⟩ le_rfl (by dsimp; omega)
      simp [oddOrbitFiberVec_one, show l - 1 - a < 2 * n by omega] at h0
    have hv2_nV : 2 * a + 1 ≤ l - 1 → oddOrbitFiberVec F n l 2 a ∉ V := fun ha2 h ↦ by
      have h0 := (mem_grassmannModelSubspace_iff (by omega) (by omega) _).mp h
        (⟨a, by omega⟩ : Fin _).rev (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
      simp [oddOrbitFiberVec_two, show a < 2 * n by omega] at h0
    have hv1_orthR : ∀ r ∈ R, symplecticBilinForm F n r (oddOrbitFiberVec F n l 1 a) = 0 :=
      fun r hr ↦ by
        rw [← (symplecticBilinForm_isAlt F n).neg_eq _ r, oddOrbitFiberVec_one]
        simp only [show l - 1 - a < 2 * n by omega, ↓reduceDIte, symplecticBilinForm_apply,
          neg_eq_zero]
        rw [single_dotProduct, one_mul, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k.1 < a ∨ l - 1 - a ≤ k.1
          · rw [(mem_radical_grassmannModel_iff (by omega) (by omega) r).mp hr k hk, mul_zero]
          · rw [antiDiagJ_apply]; simp [show l - 1 - a + k.1 ≠ 2 * n - 1 by omega]
    have hsep : ∀ (i j : Fin 3), (j = 2 → 2 * a + 1 ≤ l - 1) →
        (i = 0 → j ≠ 0 → ¬ ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
          s.val.mulVec (oddOrbitFiberVec F n l j a) - oddOrbitFiberVec F n l i a ∈ V) ∧
        (i = 1 → j = 2 → ¬ ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
          s.val.mulVec (oddOrbitFiberVec F n l j a) - oddOrbitFiberVec F n l i a ∈ V) :=
      fun i j hj2 ↦
      ⟨by rintro rfl hne ⟨s, hs, hmem⟩
          have hsV : s.val.mulVec (oddOrbitFiberVec F n l j a) ∈ V := by
            rwa [oddOrbitFiberVec_zero, sub_zero] at hmem
          have hjV : oddOrbitFiberVec F n l j a ∈ V := by
            have h1' : oddOrbitFiberVec F n l j a ∈ V.map (Matrix.toLin' s⁻¹.val) :=
              ⟨_, hsV, by change s.inv.mulVec (s.val.mulVec _) = _
                          rw [Matrix.mulVec_mulVec, s.inv_val, Matrix.one_mulVec]⟩
            have h2' : V.map (Matrix.toLin' s⁻¹.val) = V := by
              have h3 := congrArg (Submodule.map (Matrix.toLin' s⁻¹.val)) (hS_pres s hs).1
              rw [map_toLin'_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one,
                Submodule.map_id] at h3
              exact h3.symm
            rwa [h2'] at h1'
          fin_cases j
          · exact hne rfl
          · exact hv1_nV hjV
          · exact hv2_nV (hj2 rfl) hjV,
       by rintro rfl rfl ⟨s, hs, hmem⟩; have ha2 := hj2 rfl
          have hsea : s.val.mulVec (Pi.single ⟨a, by omega⟩ 1) ∈ R := (hS_pres s hs).2 ▸
            Submodule.mem_map_of_mem ((mem_radical_grassmannModel_iff (by omega) (by omega) _).mpr
              fun k hk ↦ Pi.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega) 1)
          have hB0 : symplecticBilinForm F n (s.val.mulVec (Pi.single ⟨a, by omega⟩ 1))
              (s.val.mulVec (oddOrbitFiberVec F n l 2 a)) = 0 := by
            have h2' := (symplecticBilinForm_isAlt F n).isRefl _ _
              (LinearMap.BilinForm.mem_orthogonal_iff.mp hsea.2 _ hmem)
            rwa [map_sub, hv1_orthR _ hsea, sub_zero] at h2'
          rw [symplecticBilinForm_mulVec_of_mem
              ((mem_grassmannStabilizer_iff (by omega) a).mp hs).1,
            symplecticBilinForm_apply, single_dotProduct, one_mul, Matrix.mulVec, dotProduct,
            oddOrbitFiberVec_two] at hB0
          simp only [show a < 2 * n by omega, ↓reduceDIte] at hB0
          rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (2 * n)).rev
            (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
            (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
            antiDiagJ_apply] at hB0
          simp [Fin.val_rev, show a < n by omega,
            show a + (2 * n - (a + 1)) = 2 * n - 1 by omega] at hB0⟩
    have hdisj_i : ∀ (i₁ i₂ : Fin 3), (i₁ = 2 → 2 * a + 1 ≤ l - 1) →
        (i₂ = 2 → 2 * a + 1 ≤ l - 1) →
        (P * {oddOrbitRep2 F hl hln i₁ a} * H) ∩ (P * {oddOrbitRep2 F hl hln i₂ a} * H) ≠ ∅ →
        i₁ = i₂ := fun i₁ i₂ hi1 hi2 hinter ↦ by
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨z, hz1, hz2⟩
      have hmem : ∀ (j₁ j₂ : Fin 3), z ∈ P * {oddOrbitRep2 F hl hln j₁ a} * H →
          z ∈ P * {oddOrbitRep2 F hl hln j₂ a} * H →
          ∃ s ∈ grassmannStabilizer F (by omega : l - 1 ≤ n) a,
            s.val.mulVec (oddOrbitFiberVec F n l j₂ a) - oddOrbitFiberVec F n l j₁ a ∈ V :=
        fun j₁ j₂ hja hjb ↦ (secondCell_doubleCoset_iff hl hln a _ _).mp <| by
          rcases hja with ⟨_, ⟨pa, hpa, _, rfl, rfl⟩, ha', hha', hEq1⟩
          rcases hjb with ⟨_, ⟨pb, hpb, _, rfl, rfl⟩, hb', hhb', hEq2⟩
          change pa * oddOrbitRep2 F hl hln j₁ a * ha' = z at hEq1
          change pb * oddOrbitRep2 F hl hln j₂ a * hb' = z at hEq2
          rw [← oddOrbitRep2_def F hl hln j₁ a, ← oddOrbitRep2_def F hl hln j₂ a]
          refine ⟨pb⁻¹ * pa * oddOrbitRep2 F hl hln j₁ a,
            ⟨pb⁻¹ * pa, Subgroup.mul_mem _ (Subgroup.inv_mem _ hpb) hpa, _, rfl, rfl⟩,
            ha' * hb'⁻¹, Subgroup.mul_mem _ hha' (Subgroup.inv_mem _ hhb'), ?_⟩
          change pb⁻¹ * pa * oddOrbitRep2 F hl hln j₁ a * (ha' * hb'⁻¹) =
            oddOrbitRep2 F hl hln j₂ a
          calc _ = pb⁻¹ * (pa * oddOrbitRep2 F hl hln j₁ a * ha') * hb'⁻¹ := by group
            _ = pb⁻¹ * (pb * oddOrbitRep2 F hl hln j₂ a * hb') * hb'⁻¹ := by rw [hEq1, ← hEq2]
            _ = _ := by group
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact absurd (hmem 0 1 hz1 hz2) ((hsep 0 1 (fun h ↦ by cases h)).1 rfl (by decide))
      · exact absurd (hmem 0 2 hz1 hz2) ((hsep 0 2 hi2).1 rfl (by decide))
      · exact absurd (hmem 0 1 hz2 hz1) ((hsep 0 1 (fun h ↦ by cases h)).1 rfl (by decide))
      · rfl
      · exact absurd (hmem 1 2 hz1 hz2) ((hsep 1 2 hi2).2 rfl rfl)
      · exact absurd (hmem 0 2 hz2 hz1) ((hsep 0 2 hi1).1 rfl (by decide))
      · exact absurd (hmem 1 2 hz2 hz1) ((hsep 1 2 hi1).2 rfl rfl)
      · rfl
    have huniq_cell2 : ∀ (idx₁ idx₂ : OddOrbitIndex l) (i₂ : Fin 3),
        idx₂.secondCellKey = some (a, i₂) → (i₂ = 2 → 2 * a + 1 ≤ l - 1) →
        oddOrbitRepOfIndex F hl hln idx₂ = oddOrbitRep2 F hl hln i₂ a →
        p * ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m) ∈
          P * {oddOrbitRepOfIndex F hl hln idx₁} * H →
        p * ω * (unipotentLastCol F x * embedUpperLeft (2 * n) m) ∈
          P * {oddOrbitRepOfIndex F hl hln idx₂} * H →
        idx₁ = idx₂ := fun idx₁ idx₂ i₂ hkey2 hi2 hrep2 hm1 hm2 ↦ by
      rw [hrep2] at hm2
      have hkey1 : ∃ (a₁ : ℕ) (i₁ : Fin 3), idx₁.secondCellKey = some (a₁, i₁) ∧
          a₁ ≤ (l - 1) / 2 ∧ (i₁ = 2 → 2 * a₁ + 1 ≤ l - 1) ∧
          oddOrbitRepOfIndex F hl hln idx₁ = oddOrbitRep2 F hl hln i₁ a₁ := by
        cases idx₁ with
        | cell1 b hb =>
          exact absurd (hcell1_sub b hb hm1) (Set.disjoint_right.mp hdisj
            ⟨p * ω, ⟨p, hp, ω, rfl, rfl⟩, _, Subgroup.mul_mem _
              (unipotentLastCol_mem_mirabolicSubgroup _)
              (embedUpperLeft_mem_mirabolicSubgroup _), rfl⟩)
        | cell2_1 a₁ ha₁ => exact ⟨a₁, 0, rfl, ha₁, (fun h ↦ by cases h), rfl⟩
        | cell2_2 a₁ ha₁ => exact ⟨a₁, 1, rfl, ha₁, (fun h ↦ by cases h), rfl⟩
        | cell2_3 a₁ ha₁ => exact ⟨a₁, 2, rfl, by omega, fun _ ↦ ha₁, rfl⟩
      rcases hkey1 with ⟨a₁, i₁, hkey1, ha₁, hi1, hrep1⟩
      rw [hrep1] at hm1
      have ha_eq : a₁ = a :=
        hbase_unique a₁ a ha₁ ha i₁ i₂ (Set.nonempty_iff_ne_empty.mp ⟨_, hm1, hm2⟩)
      subst ha_eq
      have hi_eq : i₁ = i₂ := hdisj_i i₁ i₂ hi1 hi2 (Set.nonempty_iff_ne_empty.mp ⟨_, hm1, hm2⟩)
      exact OddOrbitIndex.eq_of_secondCellKey_eq (by simp [hkey1]) (by rw [hkey1, hkey2, hi_eq])
    obtain ⟨h1', h2', h3'⟩ := exists_stabilizer_orbit_fiber hl hln a (by omega) v
    by_cases hvV : v ∈ V
    · exact ⟨.cell2_1 a ha, htrans (.cell2_1 a ha) 0 rfl (h1' hvV), fun idx hidx ↦
        huniq_cell2 idx (.cell2_1 a ha) 0 rfl (fun h ↦ by cases h) rfl hidx
          (htrans (.cell2_1 a ha) 0 rfl (h1' hvV))⟩
    · by_cases hRv : ∀ r ∈ R, symplecticBilinForm F n r v = 0
      · exact ⟨.cell2_2 a ha, htrans (.cell2_2 a ha) 1 rfl (h2' hvV hRv), fun idx hidx ↦
          huniq_cell2 idx (.cell2_2 a ha) 1 rfl (fun h ↦ by cases h) rfl hidx
            (htrans (.cell2_2 a ha) 1 rfl (h2' hvV hRv))⟩
      · push Not at hRv; obtain ⟨ha3, hs3⟩ := h3' hvV hRv
        exact ⟨.cell2_3 a ha3, htrans (.cell2_3 a ha3) 2 rfl hs3, fun idx hidx ↦
          huniq_cell2 idx (.cell2_3 a ha3) 2 rfl (fun _ ↦ ha3) rfl hidx
            (htrans (.cell2_3 a ha3) 2 rfl hs3)⟩

end OddParabolicOrbits

/-! ### Section 2: Three-orbit decomposition and stabilizer Levi projections in `GL_5` -/

section GL5OrbitGeometry

/-- Cyclic shift permutation `0 ↦ 3, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2` on `Fin 4`, relating the standard
`P_{1,4}` lower-right Levi block `(e_2, f_2, f_1, e_5)` to the `ω`-conjugated basis
`(e_5, e_2, f_2, f_1)` in `GL_5`. -/
def gl5ShiftPerm : Equiv.Perm (Fin 4) where
  toFun i := ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit action of `PadicGL.gl5ShiftPerm`. -/
@[simp, grind =] lemma gl5ShiftPerm_apply (i : Fin 4) :
    gl5ShiftPerm i = ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Explicit inverse action of `PadicGL.gl5ShiftPerm`. -/
@[simp, grind =] lemma gl5ShiftPerm_symm_apply (i : Fin 4) :
    gl5ShiftPerm.symm i = ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Permutation matrix of `PadicGL.gl5ShiftPerm` in `GL_4`. -/
def gl5ShiftUnit (R : Type*) [CommRing R] : GL (Fin 4) R := permUnit R gl5ShiftPerm

/-- Defining formula for `PadicGL.gl5ShiftUnit`. -/
lemma gl5ShiftUnit_def (R : Type*) [CommRing R] :
    gl5ShiftUnit R = permUnit R gl5ShiftPerm := rfl

/-- The `4 × 4` block matrix $\mathrm{diag}(\begin{pmatrix} s & y \\ 0 & 1 \end{pmatrix}, 1)$
in the lower-right Levi factor of $P_{1,4}(F) \cap \mathrm{Sp}_4(F)$ for $s \in \mathrm{Sp}_2(F)$
and $y \in F^2$. -/
def gl5ClosedBlock (F : Type*) [CommRing F] (s : antiDiagSymplectic F 1) (y : Fin 2 → F) :
    GL (Fin 4) F :=
  embedUpperLeft 3 (unipotentLastCol F y * embedUpperLeft 2 s.1)

/-- Defining formula for `PadicGL.gl5ClosedBlock`. -/
lemma gl5ClosedBlock_def (F : Type*) [CommRing F] (s : antiDiagSymplectic F 1) (y : Fin 2 → F) :
    gl5ClosedBlock F s y = embedUpperLeft 3 (unipotentLastCol F y * embedUpperLeft 2 s.1) := rfl

/-- Explicit entry formula for `PadicGL.gl5ClosedBlock`. -/
@[simp, grind =] lemma gl5ClosedBlock_apply (F : Type*) [CommRing F] (s : antiDiagSymplectic F 1)
    (y : Fin 2 → F) (i j : Fin 4) :
    (gl5ClosedBlock F s y).val i j =
      if hi : i.1 < 2 then
        if hj : j.1 < 2 then s.1.val ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if j.1 = 2 then y ⟨i.1, hi⟩ else 0
      else if i = j then 1 else 0 := by
  rw [gl5ClosedBlock_def, embedUpperLeft_val]
  by_cases hi3 : i.1 < 3 <;> by_cases hj3 : j.1 < 3
  · simp only [hi3, hj3, ↓reduceDIte, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
      unipotentLastCol_apply, embedUpperLeft_val]
    fin_cases i <;> fin_cases j <;> simp at hi3 hj3 ⊢
  · fin_cases i <;> fin_cases j <;> simp at hi3 hj3 ⊢
  · fin_cases i <;> fin_cases j <;> simp at hi3 hj3 ⊢
  · fin_cases i <;> fin_cases j <;> simp at hi3 hj3 ⊢

/-- **Exact 3-orbit decomposition of $\mathrm{GL}_5(F) = P_{1,4} \mathrm{Sp}_4 \sqcup
P_{1,4} \omega \mathrm{Sp}_4 \sqcup P_{1,4} \omega u(e_1) \mathrm{Sp}_4$**: every
$g \in \mathrm{GL}_5(F)$ lies in a unique one of the three double cosets. -/
theorem gl5_three_orbit_decomp (F : Type*) [Field F] :
    let P : Set (GL (Fin 5) F) := (twoBlockParabolicFin F 1 (by decide : 1 ≤ 5) : Set _)
    let H : Set (GL (Fin 5) F) := (antiDiagSymplecticOdd F 2 : Set _)
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let O0 : Set (GL (Fin 5) F) := P * H
    let O1 : Set (GL (Fin 5) F) := P * {ω} * H
    let O2 : Set (GL (Fin 5) F) := P * {ω * unipotentLastCol F (Pi.single (0 : Fin 4) 1)} * H
    O0 ∪ O1 ∪ O2 = Set.univ ∧ Disjoint O0 O1 ∧ Disjoint O0 O2 ∧ Disjoint O1 O2 := by
  intro P H ω O0 O1 O2
  let f : OddOrbitIndex 1 → GL (Fin 5) F :=
    oddOrbitRepOfIndex F (n := 2) (l := 1) le_rfl (by decide)
  have hrep0 : f (.cell1 0 (by decide)) = 1 := by simp [f]
  have hrep1 : f (.cell2_1 0 (by decide)) = ω := by
    simp only [f, oddOrbitRepOfIndex_cell2_1]
    rw [oddOrbitRep2_def, grassmannRep_zero, oddOrbitFiberVec_zero, map_one, mul_one,
      Units.val_one, Matrix.one_mulVec, unipotentLastCol_zero, mul_one]
  have hrep2 : f (.cell2_2 0 (by decide)) =
      ω * unipotentLastCol F (Pi.single (0 : Fin 4) 1) := by
    simp only [f, oddOrbitRepOfIndex_cell2_2]
    rw [oddOrbitRep2_def, grassmannRep_zero, map_one, mul_one, Units.val_one, Matrix.one_mulVec,
      oddOrbitFiberVec_one]
    simp only [show 1 - 1 - 0 < 2 * 2 by decide, ↓reduceDIte]; rfl
  have hO0 : O0 = P * {f (.cell1 0 (by decide))} * H := by
    rw [hrep0]; ext g; simp [O0, Set.mem_mul]
  have hO1 : O1 = P * {f (.cell2_1 0 (by decide))} * H := by rw [hrep1]
  have hO2 : O2 = P * {f (.cell2_2 0 (by decide))} * H := by rw [hrep2]
  have hcases : ∀ idx : OddOrbitIndex 1,
      idx = .cell1 0 (by decide) ∨ idx = .cell2_1 0 (by decide) ∨
        idx = .cell2_2 0 (by decide) := by
    intro idx; cases idx with
    | cell1 a ha => left; (have h0 : a = 0 := by omega); subst h0; rfl
    | cell2_1 a ha => right; left; (have h0 : a = 0 := by omega); subst h0; rfl
    | cell2_2 a ha => right; right; (have h0 : a = 0 := by omega); subst h0; rfl
    | cell2_3 a ha => omega
  refine ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_,
    Set.disjoint_left.mpr fun g hg0 hg1 ↦ ?_,
    Set.disjoint_left.mpr fun g hg0 hg2 ↦ ?_,
    Set.disjoint_left.mpr fun g hg1 hg2 ↦ ?_⟩
  · obtain ⟨idx, hidx, -⟩ := oddParabolicOrbit_decomp F (n := 2) (l := 1) le_rfl (by decide) g
    rcases hcases idx with rfl | rfl | rfl
    · exact Or.inl (Or.inl (hO0.symm ▸ hidx))
    · exact Or.inl (Or.inr (hO1.symm ▸ hidx))
    · exact Or.inr (hO2.symm ▸ hidx)
  · obtain ⟨_, _, hu⟩ := oddParabolicOrbit_decomp F (n := 2) (l := 1) le_rfl (by decide) g
    cases (hu (.cell1 0 (by decide)) (hO0 ▸ hg0)).trans
      (hu (.cell2_1 0 (by decide)) (hO1 ▸ hg1)).symm
  · obtain ⟨_, _, hu⟩ := oddParabolicOrbit_decomp F (n := 2) (l := 1) le_rfl (by decide) g
    cases (hu (.cell1 0 (by decide)) (hO0 ▸ hg0)).trans
      (hu (.cell2_2 0 (by decide)) (hO2 ▸ hg2)).symm
  · obtain ⟨_, _, hu⟩ := oddParabolicOrbit_decomp F (n := 2) (l := 1) le_rfl (by decide) g
    cases (hu (.cell2_1 0 (by decide)) (hO1 ▸ hg1)).trans
      (hu (.cell2_2 0 (by decide)) (hO2 ▸ hg2)).symm

/-- **Openness of the affine chart $\mathcal{O}_{1,0} \cup \mathcal{O}_{2,0}$ in
$\mathrm{GL}_5(F)$**: it is the complement of the closed orbit
$\mathcal{O}_0^1 = P_{1,4} \mathrm{Sp}_4$. -/
theorem gl5_isOpen_affineChart (F : Type*) [Field F] [TopologicalSpace F] [T1Space F]
    [IsTopologicalRing F] :
    let P : Set (GL (Fin 5) F) := (twoBlockParabolicFin F 1 (by decide : 1 ≤ 5) : Set _)
    let H : Set (GL (Fin 5) F) := (antiDiagSymplecticOdd F 2 : Set _)
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let O0 : Set (GL (Fin 5) F) := P * H
    let O1 : Set (GL (Fin 5) F) := P * {ω} * H
    let O2 : Set (GL (Fin 5) F) := P * {ω * unipotentLastCol F (Pi.single (0 : Fin 4) 1)} * H
    O1 ∪ O2 = O0ᶜ ∧ IsOpen (O1 ∪ O2) := by
  intro P H ω O0 O1 O2
  obtain ⟨huniv, hd01, hd02, -⟩ := gl5_three_orbit_decomp F
  have heq : O1 ∪ O2 = O0ᶜ := Set.ext fun g ↦
    ⟨by rintro (h1 | h2) h0
        · exact Set.disjoint_left.mp hd01 h0 h1
        · exact Set.disjoint_left.mp hd02 h0 h2,
     fun hn0 ↦ by
       rcases (huniv.symm ▸ Set.mem_univ g : g ∈ O0 ∪ O1 ∪ O2) with (h0 | h1) | h2
       · exact absurd h0 hn0
       · exact Or.inl h1
       · exact Or.inr h2⟩
  exact ⟨heq, heq ▸ (isClosed_twoBlockParabolic_mul_antiDiagSymplecticOdd F (n := 2) (l := 1)
    (by decide)).isOpen_compl⟩

/-- **Openness of the open orbit $\mathcal{O}_{2,0} = P_{1,4} \omega u(e_1) \mathrm{Sp}_4$ in
$\mathrm{GL}_5(F)$**: the middle orbit $\mathcal{O}_{1,0} = P_{1,4} \omega \mathrm{Sp}_4$ is
closed (defined by vanishing of the first four entries of the first column of $g^{-1}$), so
$\mathcal{O}_{2,0}$ is open. -/
theorem gl5_isOpen_openOrbit (F : Type*) [Field F] [TopologicalSpace F] [T1Space F]
    [IsTopologicalRing F] :
    let P : Set (GL (Fin 5) F) := (twoBlockParabolicFin F 1 (by decide : 1 ≤ 5) : Set _)
    let H : Set (GL (Fin 5) F) := (antiDiagSymplecticOdd F 2 : Set _)
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let O1 : Set (GL (Fin 5) F) := P * {ω} * H
    let O2 : Set (GL (Fin 5) F) := P * {ω * unipotentLastCol F (Pi.single (0 : Fin 4) 1)} * H
    IsClosed O1 ∧ IsOpen O2 := by
  intro P H ω O1 O2
  have hω_apply : ∀ a b : Fin 5,
      ω.val a b = if a = Equiv.swap (0 : Fin 5) (Fin.last 4) b then 1 else 0 := fun a b ↦ by
    simp [ω, show (⟨4, by decide⟩ : Fin 5) = Fin.last 4 from rfl]
  have hω_inv : ω⁻¹ = ω := swapLastUnit_inv (R := F) (n := 2) (l := 1) le_rfl (by decide)
  have hO1_eq : O1 = {g : GL (Fin 5) F | ∀ i : Fin 4, g.inv i.castSucc 0 = 0} := by
    ext g; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩ i
      have hp0 : ∀ k : Fin 5, 1 ≤ k.1 → (p⁻¹).val k 0 = 0 := fun k hk ↦
        (mem_twoBlockParabolicFin_iff (by decide)).mp (Subgroup.inv_mem _ hp) k 0 hk (by decide)
      have hg_inv : (p * ω * embedUpperLeft 4 h)⁻¹ =
          embedUpperLeft 4 h⁻¹ * ω * p⁻¹ := by
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev, map_inv, hω_inv]; group
      change ((p * ω * embedUpperLeft 4 h)⁻¹).val i.castSucc 0 = 0
      rw [hg_inv, Units.val_mul, Units.val_mul]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin 5)
        (fun k _ hk0 ↦ by rw [hp0 k (by omega), mul_zero]) (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single (Fin.last 4)]
      · have hz : (embedUpperLeft 4 h⁻¹).val i.castSucc (Fin.last 4) = 0 := by
          rw [embedUpperLeft_val]; simp [i.2]
        rw [hz, zero_mul, zero_mul]
      · intro k _ hk4; rw [hω_apply]
        have hne : k ≠ Equiv.swap (0 : Fin 5) (Fin.last 4) 0 := by
          rw [Equiv.swap_apply_left]; exact hk4
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro hg
      have hgw : g * ω ∈ twoBlockParabolicFin F 1 (by decide : 1 ≤ 5) := by
        rw [show g * ω ∈ twoBlockParabolicFin F 1 (by decide) ↔
          (g * ω)⁻¹ ∈ twoBlockParabolicFin F 1 (by decide) from
            ⟨Subgroup.inv_mem _, fun h ↦ by simpa using Subgroup.inv_mem _ h⟩]
        rw [mem_twoBlockParabolicFin_iff]; intro i j hi hj
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        change (ω⁻¹ * g⁻¹).val i 0 = 0
        rw [hω_inv, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single
          (Equiv.swap (0 : Fin 5) (Fin.last 4) i)]
        · rw [hω_apply, Equiv.swap_apply_self]; simp only [↓reduceIte, one_mul]
          fin_cases i
          · exact absurd hi (by decide)
          · exact hg 1
          · exact hg 2
          · exact hg 3
          · exact hg 0
        · intro k _ hk; rw [hω_apply]
          have hne : i ≠ Equiv.swap (0 : Fin 5) (Fin.last 4) k := fun h0 ↦
            hk (by rw [h0, Equiv.swap_apply_self])
          simp only [hne, ↓reduceIte, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      refine ⟨(g * ω) * ω, ⟨g * ω, hgw, ω, rfl, rfl⟩, 1, Subgroup.one_mem _, ?_⟩
      change g * ω * ω * 1 = g
      have hω2 : ω * ω = 1 := by
        calc ω * ω = ω * ω⁻¹ := by rw [hω_inv]
          _ = 1 := mul_inv_cancel ω
      rw [mul_one, mul_assoc, hω2, mul_one]
  have hO1_closed : IsClosed O1 := by
    rw [hO1_eq]
    have hset : {g : GL (Fin 5) F | ∀ i : Fin 4, g.inv i.castSucc 0 = 0} =
        ⋂ i : Fin 4, (fun g : GL (Fin 5) F ↦ g.inv i.castSucc 0) ⁻¹' {0} := by
      ext g; simp
    rw [hset]
    have hcont : Continuous fun g : GL (Fin 5) F ↦ g.inv := Units.continuous_coe_inv
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage
      ((continuous_apply (0 : Fin 5)).comp ((continuous_apply i.castSucc).comp hcont))
  obtain ⟨_, hchart_open⟩ := gl5_isOpen_affineChart F
  obtain ⟨_, _, _, hd12⟩ := gl5_three_orbit_decomp F
  have hO2_eq : O2 = (O1 ∪ O2) ∩ O1ᶜ := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun h2 ↦ ⟨Or.inr h2, fun h1 ↦ Set.disjoint_left.mp hd12 h1 h2⟩,
      fun ⟨h12, hn1⟩ ↦ h12.resolve_left hn1⟩
  exact ⟨hO1_closed, hO2_eq ▸ hchart_open.inter hO1_closed.isOpen_compl⟩

private lemma omega_conj_embedUpperLeft_gl5 (F : Type*) [Field F] (h : GL (Fin 4) F) :
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let e : GL (Fin 5) F ≃* GL (Fin (1 + 4)) F := Equiv.reindexGL (finCongr rfl) F
    e (ω * embedUpperLeft 4 h * ω⁻¹) =
      embedBlockDiag 1 4 (1, gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹) := by
  intro ω e; apply Units.ext; ext i j
  rw [reindexGL_val, Units.val_mul, Units.val_mul,
    show ω⁻¹ = ω from swapLastUnit_inv (R := F) (n := 2) (l := 1) le_rfl (by decide)]
  have hω : ∀ a b : Fin 5,
      ω.val a b = if a = Equiv.swap (0 : Fin 5) (Fin.last 4) b then 1 else 0 := fun a b ↦ by
    simp [ω, show (⟨4, by decide⟩ : Fin 5) = Fin.last 4 from rfl]
  have hsum : ∀ a b : Fin 5, (ω.val * (embedUpperLeft 4 h).val * ω.val) a b =
      (embedUpperLeft 4 h).val (Equiv.swap (0 : Fin 5) (Fin.last 4) a)
        (Equiv.swap (0 : Fin 5) (Fin.last 4) b) := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap (0 : Fin 5) (Fin.last 4) b)
      (fun k _ hk ↦ by rw [hω]; simp only [hk, ↓reduceIte, mul_zero])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    rw [hω]; simp only [↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap (0 : Fin 5) (Fin.last 4) a)
      (fun k _ hk ↦ by
        rw [hω]
        have hne : a ≠ Equiv.swap (0 : Fin 5) (Fin.last 4) k := fun h0 ↦
          hk (by rw [h0, Equiv.swap_apply_self])
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    rw [hω, Equiv.swap_apply_self]; simp
  have hsw : ∀ a : Fin 5, Equiv.swap (0 : Fin 5) (4 : Fin 5) a =
      match a with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 := fun a ↦ by
    fin_cases a <;> decide
  change (ω.val * (embedUpperLeft 4 h).val * ω.val) i j = _
  rw [hsum, embedUpperLeft_val, embedBlockDiag_apply]
  have hsh : ∀ a b : Fin 4, (gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹).val a b =
      h.val (gl5ShiftPerm.symm a) (gl5ShiftPerm.symm b) := fun a b ↦ by
    rw [gl5ShiftUnit_def]; exact permUnit_conj_apply gl5ShiftPerm h a b
  fin_cases i <;> fin_cases j <;>
    simp [hsh, show Fin.last 4 = (4 : Fin 5) from rfl, hsw]

/-- **Levi projection of the middle-orbit stabilizer in $\mathrm{GL}_5(F)$**: the Levi image of
$P_{1,4} \cap \omega \mathrm{Sp}_4 \omega^{-1}$ in $\mathrm{GL}_1(F) \times \mathrm{GL}_4(F)$ is
$\{(1, S h S^{-1}) \mid h \in \mathrm{Sp}_4(F)\}$ (where $S = \mathrm{gl5ShiftUnit}\ F$ aligns the
coordinate basis). -/
theorem gl5_stab_omega_leviProj_range (F : Type*) [Field F] :
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let e : GL (Fin 5) F ≃* GL (Fin (1 + 4)) F := Equiv.reindexGL (finCongr rfl) F
    (twoBlockLeviProj F 1 4) ''
        {p : twoBlockParabolic F 1 4 |
          ∃ h ∈ antiDiagSymplectic F 2, p.1 = e (ω * embedUpperLeft 4 h * ω⁻¹)} =
      {x : GL (Fin 1) F × GL (Fin 4) F |
        x.1 = 1 ∧ ∃ h ∈ antiDiagSymplectic F 2,
          x.2 = gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹} := by
  intro ω e; ext ⟨g₁, g₂⟩; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨h, hh, hp⟩, hproj⟩
    have hdiag : p.1 = embedBlockDiag 1 4 (1, gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹) :=
      hp.trans (omega_conj_embedUpperLeft_gl5 F h)
    have h1 : g₁ = 1 := by
      have h0 : (twoBlockLeviProj F 1 4 p).1 = g₁ := congrArg Prod.fst hproj
      rw [← h0]; apply Units.ext; ext i j
      rw [twoBlockLeviProj_fst_apply, hdiag, embedBlockDiag_apply]
      fin_cases i; fin_cases j; simp
    have h2 : g₂ = gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹ := by
      have h0 : (twoBlockLeviProj F 1 4 p).2 = g₂ := congrArg Prod.snd hproj
      rw [← h0]; apply Units.ext; ext i j
      rw [twoBlockLeviProj_snd_apply, hdiag, embedBlockDiag_apply]; simp
    exact ⟨h1, h, hh, h2⟩
  · rintro ⟨rfl, h, hh, rfl⟩
    have hdiag := omega_conj_embedUpperLeft_gl5 F h
    have hpP : e (ω * embedUpperLeft 4 h * ω⁻¹) ∈ twoBlockParabolic F 1 4 := by
      rw [hdiag, mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      rw [embedBlockDiag_apply]; simp [show ¬ i.1 < 1 by omega, hj]
    refine ⟨⟨e (ω * embedUpperLeft 4 h * ω⁻¹), hpP⟩, ⟨h, hh, rfl⟩, ?_⟩
    apply Prod.ext <;> apply Units.ext <;> ext i j
    · change (e (ω * embedUpperLeft 4 h * ω⁻¹)).val (Fin.castAdd 4 i) (Fin.castAdd 4 j) = _
      rw [hdiag, embedBlockDiag_apply]; fin_cases i; fin_cases j; simp
    · change (e (ω * embedUpperLeft 4 h * ω⁻¹)).val (Fin.natAdd 1 i) (Fin.natAdd 1 j) = _
      rw [hdiag, embedBlockDiag_apply]; simp

/-- **Levi projection of the open-orbit stabilizer in $\mathrm{GL}_5(F)$**: the Levi image of
$P_{1,4} \cap (\omega u(e_1)) \mathrm{Sp}_4 (\omega u(e_1))^{-1}$ in
$\mathrm{GL}_1(F) \times \mathrm{GL}_4(F)$ is
$\{(1, S h S^{-1}) \mid h \in P(\mathrm{Sp}_4(F))\}$. -/
theorem gl5_stab_open_leviProj_range (F : Type*) [Field F] :
    let ω : GL (Fin 5) F := swapLastUnit F (n := 2) (l := 1) le_rfl (by decide)
    let r : GL (Fin 5) F := ω * unipotentLastCol F (Pi.single (0 : Fin 4) 1)
    let e : GL (Fin 5) F ≃* GL (Fin (1 + 4)) F := Equiv.reindexGL (finCongr rfl) F
    (twoBlockLeviProj F 1 4) ''
        {p : twoBlockParabolic F 1 4 |
          ∃ h ∈ antiDiagSymplectic F 2, p.1 = e (r * embedUpperLeft 4 h * r⁻¹)} =
      {x : GL (Fin 1) F × GL (Fin 4) F |
        x.1 = 1 ∧ ∃ h ∈ symplecticMirabolic F 2,
          x.2 = gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹} := by
  intro ω r e; ext ⟨g₁, g₂⟩; simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hr_conj : ∀ h : GL (Fin 4) F,
      r * embedUpperLeft 4 h * r⁻¹ =
        ω * unipotentLastCol F (Pi.single 0 1 - h.val.mulVec (Pi.single 0 1)) *
          embedUpperLeft 4 h * ω⁻¹ := fun h ↦ by
    dsimp only [r]
    calc ω * unipotentLastCol F (Pi.single 0 1) * embedUpperLeft 4 h *
          (ω * unipotentLastCol F (Pi.single 0 1))⁻¹
          = ω * (unipotentLastCol F (Pi.single 0 1) *
              (embedUpperLeft 4 h * unipotentLastCol F (-(Pi.single 0 1)))) * ω⁻¹ := by
              rw [_root_.mul_inv_rev, unipotentLastCol_inv]; group
      _ = ω * (unipotentLastCol F (Pi.single 0 1) *
              unipotentLastCol F (h.val.mulVec (-(Pi.single 0 1)))) *
              embedUpperLeft 4 h * ω⁻¹ := by
              rw [embedUpperLeft_mul_unipotentLastCol]; group
      _ = _ := by
              rw [unipotentLastCol_mul, Matrix.mulVec_neg, ← sub_eq_add_neg]
  have hmem_iff : ∀ h : GL (Fin 4) F,
      e (r * embedUpperLeft 4 h * r⁻¹) ∈ twoBlockParabolic F 1 4 ↔
        h.val.mulVec (Pi.single (0 : Fin 4) 1) = Pi.single (0 : Fin 4) 1 := fun h ↦ by
    rw [hr_conj]
    have h1 : e (ω * unipotentLastCol F (Pi.single 0 1 - h.val.mulVec (Pi.single 0 1)) *
        embedUpperLeft 4 h * ω⁻¹) ∈ twoBlockParabolic F 1 4 ↔
        ω * unipotentLastCol F (Pi.single 0 1 - h.val.mulVec (Pi.single 0 1)) *
          embedUpperLeft 4 h * ω⁻¹ ∈ twoBlockParabolicFin F 1 (by decide : 1 ≤ 5) := by
      rw [mem_twoBlockParabolic_iff_of_field, mem_twoBlockParabolicFin_iff]
      constructor <;> intro h0 i j hi hj
      · have h2 := h0 i j hi hj; rwa [reindexGL_val] at h2
      · rw [reindexGL_val]; exact h0 i j hi hj
    rw [h1, omega_conj_mirabolic_mem (n := 2) (l := 1) le_rfl (by decide)]
    simp only [Nat.sub_self, mem_stdSpan_iff]
    constructor
    · intro ⟨_, hz⟩; ext i; exact (sub_eq_zero.mp (hz i (Nat.zero_le _))).symm
    · intro hfix
      refine ⟨(mem_twoBlockParabolicFin_iff (by decide)).mpr fun _ _ _ hj ↦ by omega,
        fun i _ ↦ by simp [hfix]⟩
  constructor
  · rintro ⟨p, ⟨h, hhSp, hp⟩, hproj⟩
    have hfix : h.val.mulVec (Pi.single (0 : Fin 4) 1) = Pi.single (0 : Fin 4) 1 :=
      (hmem_iff h).mp (hp ▸ p.2)
    have hp_simp : p.1 = embedBlockDiag 1 4 (1, gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹) := by
      rw [hp, hr_conj, hfix, sub_self, unipotentLastCol_zero, mul_one]
      exact omega_conj_embedUpperLeft_gl5 F h
    have h1 : g₁ = 1 := by
      have h0 : (twoBlockLeviProj F 1 4 p).1 = g₁ := congrArg Prod.fst hproj
      rw [← h0]; apply Units.ext; ext i j
      rw [twoBlockLeviProj_fst_apply, hp_simp, embedBlockDiag_apply]
      fin_cases i; fin_cases j; simp
    have h2 : g₂ = gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹ := by
      have h0 : (twoBlockLeviProj F 1 4 p).2 = g₂ := congrArg Prod.snd hproj
      rw [← h0]; apply Units.ext; ext i j
      rw [twoBlockLeviProj_snd_apply, hp_simp, embedBlockDiag_apply]; simp
    exact ⟨h1, h, ⟨hhSp, fun _ ↦ hfix⟩, h2⟩
  · rintro ⟨rfl, h, ⟨hhSp, hhfix⟩, rfl⟩
    have hfix : h.val.mulVec (Pi.single (0 : Fin 4) 1) = Pi.single (0 : Fin 4) 1 :=
      hhfix (by decide)
    have hpP : e (r * embedUpperLeft 4 h * r⁻¹) ∈ twoBlockParabolic F 1 4 :=
      (hmem_iff h).mpr hfix
    have hp_simp : e (r * embedUpperLeft 4 h * r⁻¹) =
        embedBlockDiag 1 4 (1, gl5ShiftUnit F * h * (gl5ShiftUnit F)⁻¹) := by
      rw [hr_conj, hfix, sub_self, unipotentLastCol_zero, mul_one]
      exact omega_conj_embedUpperLeft_gl5 F h
    refine ⟨⟨e (r * embedUpperLeft 4 h * r⁻¹), hpP⟩, ⟨h, hhSp, rfl⟩, ?_⟩
    apply Prod.ext <;> apply Units.ext <;> ext i j
    · change (e (r * embedUpperLeft 4 h * r⁻¹)).val (Fin.castAdd 4 i) (Fin.castAdd 4 j) = _
      rw [hp_simp, embedBlockDiag_apply]; fin_cases i; fin_cases j; simp
    · change (e (r * embedUpperLeft 4 h * r⁻¹)).val (Fin.natAdd 1 i) (Fin.natAdd 1 j) = _
      rw [hp_simp, embedBlockDiag_apply]; simp

private def gl5ClosedSpMat {F : Type*} [Ring F] (a00 a01 a10 a11 y0 y1 : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => a10 * y0 - a00 * y1 | 0, 2 => a11 * y0 - a01 * y1 | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => a00 | 1, 2 => a01 | 1, 3 => y0
    | 2, 0 => 0 | 2, 1 => a10 | 2, 2 => a11 | 2, 3 => y1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1

private def gl5ClosedSpInvMat {F : Type*} [Ring F]
    (a00 a01 a10 a11 b00 b01 b10 b11 y0 y1 : F) : Matrix (Fin 4) (Fin 4) F :=
  let x0 : F := a10 * y0 - a00 * y1
  let x1 : F := a11 * y0 - a01 * y1
  let w0 : F := b00 * y0 + b01 * y1
  let w1 : F := b10 * y0 + b11 * y1
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -(x0 * b00 + x1 * b10) | 0, 2 => -(x0 * b01 + x1 * b11)
    | 0, 3 => x0 * w0 + x1 * w1
    | 1, 0 => 0 | 1, 1 => b00 | 1, 2 => b01 | 1, 3 => -w0
    | 2, 0 => 0 | 2, 1 => b10 | 2, 2 => b11 | 2, 3 => -w1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 1

private lemma gl5_closed_mat_sp4 {F : Type*} [Field F]
    (a00 a01 a10 a11 b00 b01 b10 b11 y0 y1 : F)
    (hdet : a00 * a11 - a10 * a01 = 1)
    (hvi00 : a00 * b00 + a01 * b10 = 1) (hvi01 : a00 * b01 + a01 * b11 = 0)
    (hvi10 : a10 * b00 + a11 * b10 = 0) (hvi11 : a10 * b01 + a11 * b11 = 1)
    (hiv00 : b00 * a00 + b01 * a10 = 1) (hiv01 : b00 * a01 + b01 * a11 = 0)
    (hiv10 : b10 * a00 + b11 * a10 = 0) (hiv11 : b10 * a01 + b11 * a11 = 1) :
    let M := gl5ClosedSpMat a00 a01 a10 a11 y0 y1
    let Mi := gl5ClosedSpInvMat a00 a01 a10 a11 b00 b01 b10 b11 y0 y1
    M * Mi = 1 ∧ Mi * M = 1 ∧ Mᵀ * antiDiagJ F 2 * M = antiDiagJ F 2 := by
  intro M Mi
  have hJ : ∀ i j : Fin 4, antiDiagJ F 2 i j =
      if i.1 = 0 ∧ j.1 = 3 then 1 else if i.1 = 1 ∧ j.1 = 2 then 1
      else if i.1 = 2 ∧ j.1 = 1 then -1 else if i.1 = 3 ∧ j.1 = 0 then -1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [antiDiagJ_apply]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Mi, gl5ClosedSpMat, gl5ClosedSpInvMat, Matrix.of_apply, Matrix.one_apply,
        Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
      first
        | linear_combination hvi00
        | linear_combination hvi01
        | linear_combination hvi10
        | linear_combination hvi11
        | linear_combination -y0 * hvi00 - y1 * hvi01
        | linear_combination -y0 * hvi10 - y1 * hvi11
        | ring
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Mi, gl5ClosedSpMat, gl5ClosedSpInvMat, Matrix.of_apply, Matrix.one_apply,
        Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
      first
        | linear_combination hiv00
        | linear_combination hiv01
        | linear_combination hiv10
        | linear_combination hiv11
        | linear_combination -(a10 * y0 - a00 * y1) * hiv00 - (a11 * y0 - a01 * y1) * hiv10
        | linear_combination -(a10 * y0 - a00 * y1) * hiv01 - (a11 * y0 - a01 * y1) * hiv11
        | ring
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [M, gl5ClosedSpMat, Matrix.of_apply, hJ, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
      first | linear_combination hdet | linear_combination -hdet | ring

/-- **Closed-orbit stabilizer Levi subgroup in $\mathrm{GL}_5(F)$**: for every
$s \in \mathrm{Sp}_2(F)$ and $y \in F^2$, the pair $(1, \mathrm{gl5ClosedBlock}\ F\ s\ y)$ lies
in the Levi projection of $P_{1,4}(F) \cap \mathrm{Sp}_4(F)$. -/
theorem gl5_stab_closed_leviProj_contains (F : Type*) [Field F] (s : antiDiagSymplectic F 1)
    (y : Fin 2 → F) :
    let e : GL (Fin 5) F ≃* GL (Fin (1 + 4)) F := Equiv.reindexGL (finCongr rfl) F
    (1, gl5ClosedBlock F s y) ∈ (twoBlockLeviProj F 1 4) ''
      {p : twoBlockParabolic F 1 4 | p.1 ∈ (antiDiagSymplecticOdd F 2).map e.toMonoidHom} := by
  intro e
  have hs_det : s.1.val 0 0 * s.1.val 1 1 - s.1.val 1 0 * s.1.val 0 1 = 1 := by
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A 0 1)
      ((mem_antiDiagSymplectic_iff F).mp s.2)
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, antiDiagJ_apply] at h0
    linear_combination h0
  have hvi : ∀ a b : Fin 2, s.1.val a 0 * s.1.inv 0 b + s.1.val a 1 * s.1.inv 1 b =
      if a = b then 1 else 0 := fun a b ↦ by
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A a b) s.1.val_inv
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h0
  have hiv : ∀ a b : Fin 2, s.1.inv a 0 * s.1.val 0 b + s.1.inv a 1 * s.1.val 1 b =
      if a = b then 1 else 0 := fun a b ↦ by
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A a b) s.1.inv_val
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h0
  have hmul := gl5_closed_mat_sp4 (s.1.val 0 0) (s.1.val 0 1) (s.1.val 1 0) (s.1.val 1 1)
    (s.1.inv 0 0) (s.1.inv 0 1) (s.1.inv 1 0) (s.1.inv 1 1) (y 0) (y 1) hs_det
    (by simpa [Fin.reduceEq] using hvi 0 0) (by simpa [Fin.reduceEq] using hvi 0 1)
    (by simpa [Fin.reduceEq] using hvi 1 0) (by simpa [Fin.reduceEq] using hvi 1 1)
    (by simpa [Fin.reduceEq] using hiv 0 0) (by simpa [Fin.reduceEq] using hiv 0 1)
    (by simpa [Fin.reduceEq] using hiv 1 0) (by simpa [Fin.reduceEq] using hiv 1 1)
  let h : GL (Fin 4) F := ⟨_, _, hmul.1, hmul.2.1⟩
  have hhSp : h ∈ antiDiagSymplectic F 2 := (mem_antiDiagSymplectic_iff F).mpr hmul.2.2
  have hpP : e (embedUpperLeft 4 h) ∈ twoBlockParabolic F 1 4 := by
    rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
    rw [reindexGL_val, embedUpperLeft_val]
    fin_cases i <;> fin_cases j <;> first | (dsimp at hi hj; omega) | simp [h, gl5ClosedSpMat]
  refine ⟨⟨e (embedUpperLeft 4 h), hpP⟩,
    ⟨embedUpperLeft 4 h, ⟨h, hhSp, rfl⟩, rfl⟩, ?_⟩
  apply Prod.ext <;> apply Units.ext <;> ext i j
  · rw [twoBlockLeviProj_fst_apply, reindexGL_val, embedUpperLeft_val]
    fin_cases i; fin_cases j; simp [h, gl5ClosedSpMat]
  · rw [twoBlockLeviProj_snd_apply, reindexGL_val, embedUpperLeft_val, gl5ClosedBlock_apply]
    fin_cases i <;> fin_cases j <;> simp [h, gl5ClosedSpMat]

/-- Non-vacuity witness over `ℚ`: the three double cosets of `P_{1,4} \ GL_5(ℚ) / Sp_4(ℚ)` are
pairwise disjoint and nonempty (`1`, `ω`, `ω u(e_1)`). -/
theorem exists_wittOrbit_nontrivial :
    let P : Set (GL (Fin 5) ℚ) := (twoBlockParabolicFin ℚ 1 (by decide : 1 ≤ 5) : Set _)
    let H : Set (GL (Fin 5) ℚ) := (antiDiagSymplecticOdd ℚ 2 : Set _)
    let ω : GL (Fin 5) ℚ := swapLastUnit ℚ (n := 2) (l := 1) le_rfl (by decide)
    let r2 : GL (Fin 5) ℚ := ω * unipotentLastCol ℚ (Pi.single (0 : Fin 4) 1)
    (1 : GL (Fin 5) ℚ) ∈ P * H ∧ ω ∈ P * {ω} * H ∧ r2 ∈ P * {r2} * H ∧
      Disjoint (P * H) (P * {ω} * H) ∧ Disjoint (P * {ω} * H) (P * {r2} * H) := by
  intro P H ω r2
  obtain ⟨_, hd01, _, hd12⟩ := gl5_three_orbit_decomp ℚ
  exact ⟨⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, mul_one 1⟩,
    ⟨1 * ω, ⟨1, Subgroup.one_mem _, ω, rfl, rfl⟩, 1, Subgroup.one_mem _, by simp⟩,
    ⟨1 * r2, ⟨1, Subgroup.one_mem _, r2, rfl, rfl⟩, 1, Subgroup.one_mem _, by simp⟩,
    hd01, hd12⟩

end GL5OrbitGeometry

end PadicGL
