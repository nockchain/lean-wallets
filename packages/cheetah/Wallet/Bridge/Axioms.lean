import Wallet.Bridge.Field
import Wallet.Bridge.Curve
import Wallet.Bridge.Verify

/-! Axiom footprint of this module group (expected: propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Bridge.conv_mul
#print axioms Wallet.Bridge.conv_pow
#print axioms Wallet.Bridge.conv_inv
#print axioms Wallet.Bridge.toExt_conv_inv
#print axioms Wallet.Bridge.conv_sub
#print axioms Wallet.Bridge.conv_neg
#print axioms Wallet.Bridge.conv_b
#print axioms Wallet.Bridge.convPt_gen
#print axioms Wallet.Bridge.doubleWith_convPt
#print axioms Wallet.Bridge.addWith_convPt_of_curveRel
#print axioms Wallet.Bridge.scalarWith_convPt
#print axioms Wallet.Bridge.curveRel_chScal
#print axioms Wallet.Bridge.toPoint_chScal
#print axioms Wallet.Bridge.toPoint_chScal_gen
#print axioms Wallet.Bridge.valid_of_onCurve
#print axioms Wallet.Bridge.verifyStrict_sound
#print axioms Wallet.Bridge.verifyStrict_sound_G
