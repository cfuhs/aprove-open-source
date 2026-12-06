package aprove.verification.dpframework.DPProblem.tolctrs;

import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.io.OutputStreamWriter;
import java.io.Writer;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.logging.Level;
import java.util.logging.Logger;

import aprove.Globals;
import aprove.solver.Engines.ExecHelper;
import aprove.strategies.Abortions.Abortion;
import aprove.verification.oldframework.Utility.GenericStructures.Triple;

/**
 * Calls a termCOMP-compliant external tool for termination analysis
 * and provides its response.
 */
public class TermCompToolCaller {

    private static final Logger log = Logger.getLogger("aprove.verification.dpframework.DPProblem.tolctrs.CrestCaller");

    private final List<String> command;

    /**
     * The command prefix for the call to the external tool. Currently
     * no explicit timeout parameter is supported -- the tool will
     * be called via the prefix, followed by the path to the input file.
     * The name of the input file will currently have the suffix ".ari",
     * which may or may not be what the tool needs.
     *
     * @param command starts with the executable name and is followed by
     *                possible arguments
     */
    public TermCompToolCaller(List<String> command) {
        this.command = command;
    }

    /**
     * Solves a given problem using an external tool that takes a filename
     * for the input as an argument. Interpretation of the tool's output
     * (e.g., solution found/not found) is up to the caller.
     *
     * @param problem to be solved by the external tool
     * @param aborter
     * @return a list of the lines printed to stdout by the external tool,
     *  null if something went wrong
     */
    public List<String> solve(String problem, Abortion aborter) {
        List<String> fullCommand = null;
        File tempProblemFile = null;
        try {
            tempProblemFile = writeToFile(problem);

            fullCommand = new ArrayList<>(this.command);
            fullCommand.add(tempProblemFile.getAbsolutePath());

            Triple<Integer, List<String>, List<String>> externalToolOutput
                = ExecHelper.execAndGetExitCode(fullCommand, Map.of(), aborter);

            int externalExitCode = externalToolOutput.x;
            if (externalExitCode != 0 && !aborter.isAborted()) {
                if (log.isLoggable(Level.INFO)) {
                    log.info("Running an external termination tool finished with non-zero exit code "
                            + externalExitCode + " when running command: \n" + fullCommand);
                }
            }
            aborter.checkAbortion();

            List<String> externalStdout = externalToolOutput.y;
            return externalStdout;
        } catch (IOException | InterruptedException e) {
            if (Globals.DEBUG_FUHS) {
                IO.println(e.getClass().getSimpleName()
                + " when trying to run command: \n" + fullCommand);
            }
            if (log.isLoggable(Level.WARNING)) {
                log.warning(e.getClass().getSimpleName()
                    + " when trying to run command: \n" + fullCommand);
            }
            return null;
        } finally {
            // don't forget to clean up, no matter what happened
            if (tempProblemFile != null) {
                tempProblemFile.delete();
            }
        }
    }

    /**
     * Writes problem to a temporary file and returns a handle to this file.
     *
     * @param problem an arbitrary string
     * @return a handle to the file that was written
     * @throws IOException if something went wrong during IO
     */
    private static File writeToFile(String problem) throws IOException {
        File tempProblemFile = File.createTempFile("aproveExternalTool", ".ari");
        OutputStream externalToolOutputStream = new FileOutputStream(tempProblemFile);
        try (Writer fileWriter = new OutputStreamWriter(externalToolOutputStream)) {
            fileWriter.write(problem);
        }
        return tempProblemFile;
    }
}
