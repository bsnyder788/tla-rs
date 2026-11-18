import tla2sany.st.TreeNode;
import java.io.*;
import java.nio.charset.StandardCharsets;

/**
 * Dumps SANY's syntax tree (as the formatter gets it from formatter.SANYWrapper)
 * for each file given, in the format of the Rust `formatter::st::Tree::dump`.
 * Used by `scripts/compare_format.py --tree`.
 */
public class DumpST {
    static StringBuilder sb;
    static String esc(String s) {
        StringBuilder b = new StringBuilder();
        for (char c : s.toCharArray()) {
            if (c == '\n') b.append("\\n"); else if (c == '\r') b.append("\\r"); else if (c == '\t') b.append("\\t");
            else if (c == '\\') b.append("\\\\"); else if (c == '|') b.append("\\|"); else b.append(c);
        }
        return b.toString();
    }
    static void dump(TreeNode n, int d) {
        for (int i = 0; i < d; i++) sb.append(' ');
        var l = n.getLocation();
        sb.append(n.getKind()).append('|').append(esc(n.getImage())).append('|')
          .append(l.beginLine()).append(',').append(l.beginColumn()).append(',')
          .append(l.endLine()).append(',').append(l.endColumn()).append('|');
        TreeNode[] z = n.zero(), o = n.one();
        sb.append(z == null ? "N" : String.valueOf(z.length)).append('|')
          .append(o == null ? "N" : String.valueOf(o.length));
        String[] pc = n.getPreComments();
        if (pc != null) for (String c : pc) sb.append("|C:").append(esc(c));
        sb.append('\n');
        if (z != null) for (TreeNode c : z) dump(c, d + 1);
        if (o != null) for (TreeNode c : o) { for (int i = 0; i <= d; i++) sb.append(' '); sb.append("ONE\n"); dump(c, d + 1); }
    }
    public static void main(String[] args) throws Exception {
        PrintStream realOut = new PrintStream(new FileOutputStream(FileDescriptor.out), true, StandardCharsets.UTF_8);
        System.setOut(new PrintStream(OutputStream.nullOutputStream()));
        for (String a : args) {
            sb = new StringBuilder();
            try {
                TreeNode root = formatter.SANYWrapper.load(new File(a));
                dump(root, 0);
                realOut.print("=== " + a + "\n" + sb);
            } catch (Throwable e) {
                realOut.print("=== " + a + "\nERROR " + e.getClass().getName() + "\n");
            }
        }
    }
}
