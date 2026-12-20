import PolyaConfocalFull2D

/-!
# Axiom Audit for PolyaConfocalFull2D

Verifies that every exported theorem depends ONLY on standard Lean 4 kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms PolyaConfocalFull2D.one_sub_sqrt_le
#print axioms PolyaConfocalFull2D.one_sub_sqrt_nonneg
#print axioms PolyaConfocalFull2D.inner_excess_nonneg
#print axioms PolyaConfocalFull2D.two_mul_inner_excess_le
#print axioms PolyaConfocalFull2D.areaExcess_nonneg
#print axioms PolyaConfocalFull2D.areaExcess_le_eps
#print axioms PolyaConfocalFull2D.exact_inner_radius_envelope
#print axioms PolyaConfocalFull2D.exact_inner_radius_tip_vanishes
#print axioms PolyaConfocalFull2D.shifted_mathieu_form_mono
#print axioms PolyaConfocalFull2D.shifted_mathieu_eig_lower_bound
#print axioms PolyaConfocalFull2D.circular_comparison_polya
#print axioms PolyaConfocalFull2D.column_split_boundary_cancel
#print axioms PolyaConfocalFull2D.hThin_f64_pos
#print axioms PolyaConfocalFull2D.hThin_f64_lt_hOut
#print axioms PolyaConfocalFull2D.hThin_f64_lt_mu2Split
#print axioms PolyaConfocalFull2D.hThin_f64_close_to_nom
#print axioms PolyaConfocalFull2D.seam_mu2_overlap_strict
#print axioms PolyaConfocalFull2D.seam_tip_strict
#print axioms PolyaConfocalFull2D.kremBands_length
#print axioms PolyaConfocalFull2D.kremBands_contiguous
#print axioms PolyaConfocalFull2D.kremBands_monotone
#print axioms PolyaConfocalFull2D.core_triangle_inside_krem
#print axioms PolyaConfocalFull2D.krem_area_bounds
#print axioms PolyaConfocalFull2D.full_2d_plane_partition_complete
#print axioms PolyaConfocalFull2D.certifierSources_count
#print axioms PolyaConfocalFull2D.certifierSources_valid_hex
#print axioms PolyaConfocalFull2D.polya_dirichlet_all_2d_confocal_elliptic_annuli_master
#print axioms PolyaConfocalFull2D.finite_plus_tail_all_k
#print axioms PolyaConfocalFull2D.witness_satisfies_master
